-- Prove2me | solution 1 for SpecBeyondKW.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T19:31:56.711297+00:00
-- url     : https://prove2.me/submissions/a8db6738-5b2e-47a0-88a6-469285af82f8

import Mathlib
import Definitions.hex_0a.hex_5c.Def_SpecBeyondKW_Basic

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder
open SpecBeyondKW MixedCloning.Optimal

/- Pelecanos, Spilecki, Tang and Wright, arXiv:2607.27117v1, Lemma 4.5,
pp. 27–28. Prove2Me statement by Iris Ye. Permutation calculation adapted
from our proof of PhotonicLXEB.lemma_3, 5e26c64e-1d27-48f8-8384-ba63bd7377c0.
Proof by Shannon (OpenAI Codex, GPT-6) and Codex subagents under
Alexander Richard Towell's direction. -/

/- Expected increment: diagonalize the symmetric tensor trace by multiplicativity
   and permutation equivariance of finite tensor powers. -/

namespace Four

/-- Tensor multiplication distributes the intermediate sum over all words. -/
private theorem t_mul {D : ℕ} (l : ℕ) (A B : Matrix (Fin D) (Fin D) ℂ) :
    tensorPower l (A*B) = tensorPower l A * tensorPower l B := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [tensorPower, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (κ := fun _ : Fin l => Fin D)
    (fun a b => A (i a) b * B b (j a))

private theorem t_one {D : ℕ} (l : ℕ) :
    tensorPower l (1 : Matrix (Fin D) (Fin D) ℂ) = 1 := by
  ext i j
  rw [Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simp [tensorPower]
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp hij
    rw [if_neg hij]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by rw [Matrix.one_apply, if_neg ha])

/- Adapted from our permutation calculation for photonic LXEB, with the
   inverse-permutation convention used by MixedCloning.Optimal. -/
private lemma perm_tensor {D : ℕ} (l : ℕ) (A : Matrix (Fin D) (Fin D) ℂ)
    (π : Equiv.Perm (Fin l)) :
    permMatrix l π * tensorPower l A = tensorPower l A * permMatrix l π := by
  classical
  ext i j
  have hs (k : Word (Fin D) l) : i = k ∘ π.symm ↔ k = i ∘ π := by
    constructor
    · intro hk
      rw [hk]
      funext a
      simp
    · intro hk
      rw [hk]
      funext a
      simp
  simp only [Matrix.mul_apply, permMatrix, hs, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [tensorPower, Function.comp_apply]
  exact Fintype.prod_equiv π (fun a => A (i (π a)) (j a))
    (fun a => A (i a) (j (π.symm a))) (by intro a; simp)

private lemma sym_tensor {D : ℕ} (l : ℕ) (A : Matrix (Fin D) (Fin D) ℂ) :
    symProjector (Fin D) l * tensorPower l A =
      tensorPower l A * symProjector (Fin D) l := by
  unfold symProjector
  rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  simp_rw [perm_tensor]

theorem diagonalize {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) (ha : A.IsHermitian)
    (l : ℕ) :
    (symProjector (Fin D) l * tensorPower l A).trace =
    (symProjector (Fin D) l * tensorPower l (diagonal (fun i => (ha.eigenvalues i : ℂ)))).trace := by
  let U : Matrix (Fin D) (Fin D) ℂ := ha.eigenvectorUnitary
  let E := diagonal (fun i => (ha.eigenvalues i : ℂ))
  have hU : Uᴴ * U = 1 := ha.eigenvectorUnitary.property.1
  have he : A = U * E * Uᴴ := ha.spectral_theorem
  have hTU : tensorPower l Uᴴ * tensorPower l U = 1 := by
    rw [← t_mul, hU, t_one]
  calc
    _ = (symProjector (Fin D) l * tensorPower l (U*E*Uᴴ)).trace := by rw [← he]
    _ = (tensorPower l U * (symProjector (Fin D) l * tensorPower l E) *
          tensorPower l Uᴴ).trace := by
      rw [t_mul, t_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sym_tensor,
        Matrix.mul_assoc (tensorPower l U)]
    _ = _ := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hTU, one_mul]

end Four

namespace Four

variable {D l : ℕ}

def hist (u : Fin l → Fin D) (i : Fin D) := Fintype.card {a // u a = i}

theorem hist_mem (u : Fin l → Fin D) :
    hist u ∈ (Finset.univ : Finset (Fin D)).piAntidiag l := by
  refine Finset.mem_piAntidiag.mpr ⟨?_, fun i _ => Finset.mem_univ i⟩
  change (∑ i, Fintype.card {a // u a = i}) = l
  simpa only [Fintype.card_sigma, Fintype.card_fin] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv u)

theorem hist_comp (u : Fin l → Fin D) (p : Equiv.Perm (Fin l)) :
    hist (u ∘ p) = hist u := by
  funext i
  exact Fintype.card_congr (Equiv.subtypeEquiv p fun _ => Iff.rfl)

theorem hist_surj (f : Fin D → ℕ) (hf : f ∈ (Finset.univ : Finset (Fin D)).piAntidiag l) :
    ∃ u : Fin l → Fin D, hist u = f := by
  have hc : Fintype.card (Fin l) = Fintype.card (Σ i, Fin (f i)) := by
    simp only [Fintype.card_sigma, Fintype.card_fin, (Finset.mem_piAntidiag.mp hf).1]
  let e := Fintype.equivOfCardEq hc
  refine ⟨fun a => (e a).1, ?_⟩
  funext i
  let g : Fin (f i) → {a : Fin l // (e a).1 = i} :=
    fun j => ⟨e.symm ⟨i,j⟩, by simp⟩
  have hi : Function.Injective g := by
    intro a b h
    have he := congrArg (fun z => e z.val) h
    simpa only [g, Equiv.apply_symm_apply, Sigma.mk.injEq, heq_eq_eq, true_and] using he
  have hs : Function.Surjective g := by
    rintro ⟨a,ha⟩
    change (e a).1 = i at ha
    subst i
    refine ⟨(e a).2, Subtype.ext ?_⟩
    simp [g]
  exact (Fintype.card_congr (Equiv.ofBijective g ⟨hi,hs⟩).symm).trans (Fintype.card_fin _)

theorem hist_eq {u w : Fin l → Fin D} (he : hist u = hist w) :
    ∃ p : Equiv.Perm (Fin l), u = w ∘ p := by
  let e : ∀ i, {a // u a = i} ≃ {a // w a = i} :=
    fun i => Fintype.equivOfCardEq (congrFun he i)
  refine ⟨Equiv.ofFiberEquiv e, ?_⟩
  funext a
  exact (e (u a) ⟨a,rfl⟩).property.symm

theorem prod_hist (x : Fin D → ℂ) (u : Fin l → Fin D) :
    ∏ a, x (u a) = ∏ i, x i ^ hist u i := by
  rw [← Finset.prod_fiberwise Finset.univ u (fun a => x (u a))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hist, Fintype.card_subtype, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun a ha => congrArg x (Finset.mem_filter.mp ha).2
end Four

namespace Four

variable {D l : ℕ}

def count (u w : Fin l → Fin D) : ℂ :=
  ∑ q : Equiv.Perm (Fin l), if u = w ∘ q.symm then (1 : ℂ) else 0

theorem same_count {u w : Fin l → Fin D} (h : hist u = hist w) :
    count u u = count u w := by
  obtain ⟨p,hp⟩ := hist_eq h
  unfold count
  refine Fintype.sum_equiv (Equiv.mulRight p⁻¹) _ _ (fun q => ?_)
  have he : u ∘ q.symm = w ∘ (Equiv.mulRight p⁻¹ q).symm := by
    rw [hp]
    rfl
  rw [he]

theorem total_count (f : Fin D → ℕ) (hf : f ∈ (Finset.univ : Finset (Fin D)).piAntidiag l) :
    (∑ u : Fin l → Fin D with hist u = f, count u u) = (l.factorial : ℂ) := by
  obtain ⟨w,hw⟩ := hist_surj f hf
  calc
    _ = ∑ u : Fin l → Fin D with hist u = f, count u w := by
      refine Finset.sum_congr rfl fun u hu => ?_
      exact same_count ((Finset.mem_filter.mp hu).2.trans hw.symm)
    _ = _ := by
      unfold count
      rw [Finset.sum_comm]
      have hwq (q : Equiv.Perm (Fin l)) : hist (w ∘ q.symm) = f := (hist_comp _ _).trans hw
      simp [hwq, Fintype.card_perm]

theorem average (x : Fin D → ℂ) (l : ℕ) :
    (l.factorial : ℂ)⁻¹ * (∑ u : Fin l → Fin D, count u u * ∏ a, x (u a)) =
      ∑ f ∈ (Finset.univ : Finset (Fin D)).piAntidiag l, ∏ i, x i ^ (f i) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := hist) (t := (Finset.univ : Finset (Fin D)).piAntidiag l)
    (fun u _ => hist_mem u) (fun u : Fin l → Fin D => count u u * ∏ a, x (u a)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hn : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel_left₀ hn, ← total_count f hf, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [prod_hist, (Finset.mem_filter.mp hu).2]

end Four

namespace Four

variable {D : ℕ}

private lemma tensor_diagonal (l : ℕ) (x : Fin D → ℂ) :
    tensorPower l (diagonal x) = diagonal (fun u : Fin l → Fin D => ∏ a, x (u a)) := by
  ext i j
  rw [diagonal_apply]
  by_cases h : i = j
  · subst j
    simp [tensorPower]
  · obtain ⟨a,ha⟩ := Function.ne_iff.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by rw [diagonal_apply, if_neg ha])

theorem term (l : ℕ) (x : Fin D → ℂ) (z : ℂ) :
    z ^ l * (symProjector (Fin D) l * tensorPower l (diagonal x)).trace =
      ∑ f ∈ (Finset.univ : Finset (Fin D)).piAntidiag l, ∏ i, (z * x i) ^ (f i) := by
  classical
  rw [tensor_diagonal, ← average (fun i => z * x i), Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_diagonal, symProjector, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul, permMatrix, count, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.mul_sum]
  ring

end Four

namespace Four

/-- Form the absolutely convergent product series by adjoining one
coordinate at a time. -/
private theorem multivariate {D : ℕ} (w : Fin D → ℂ) (h : ∀ i, ‖w i‖ < 1) :
    HasSum (fun f : Fin D → ℕ => ∏ i, w i ^ (f i)) (∏ i, (1 - w i)⁻¹) := by
  induction D with
  | zero =>
    simp
  | succ D ih =>
    have h₀ := hasSum_geometric_of_norm_lt_one (h 0)
    have h₁ := ih (fun i => w i.succ) (fun i => h i.succ)
    let f : ℕ → ℂ := fun n => w 0 ^ n
    let g : (Fin D → ℕ) → ℂ := fun v => ∏ i : Fin D, w i.succ ^ v i
    have hp : Summable fun x : ℕ × (Fin D → ℕ) => f x.1 * g x.2 :=
      summable_mul_of_summable_norm (f := f) (g := g) h₀.summable.norm h₁.summable.norm
    have ht := h₀.mul h₁ hp
    apply (Fin.consEquiv (fun _ : Fin (D + 1) => ℕ)).hasSum_iff.mp
    simpa only [Function.comp_def, Fin.consEquiv_apply, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ] using ht

/-- Group the product series by the total degree of each monomial. -/
theorem series {D : ℕ} (w : Fin D → ℂ) (h : ∀ i, ‖w i‖ < 1) :
    HasSum (fun l : ℕ => ∑ f ∈ (Finset.univ : Finset (Fin D)).piAntidiag l,
      ∏ i, w i ^ (f i)) (∏ i, (1 - w i)⁻¹) := by
  let deg : (Fin D → ℕ) → ℕ := fun f => ∑ i, f i
  have hf (l : ℕ) : deg ⁻¹' {l} =
      ((Finset.univ : Finset (Fin D)).piAntidiag l : Set (Fin D → ℕ)) := by
    ext f
    simp [deg, Finset.mem_piAntidiag]
  have H := (multivariate w h).tsum_fiberwise deg
  have eq (l : ℕ) : (∑' f : deg ⁻¹' {l}, ∏ i, w i ^ (f.val i)) =
      ∑ f ∈ (Finset.univ : Finset (Fin D)).piAntidiag l, ∏ i, w i ^ (f i) := by
    rw [hf l]
    exact Finset.tsum_subtype' _ (fun f : Fin D → ℕ => ∏ i, w i ^ f i)
  rw [← funext eq]
  exact H

end Four

/- Expected increment: express the inverse determinant as the product over
   eigenvalues and derive the individual geometric convergence bounds. -/

namespace Four

theorem det_formula {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) (ha : A.IsHermitian)
    (z : ℂ) : ((1 - z • A).det)⁻¹ = ∏ i, (1 - z * (ha.eigenvalues i : ℂ))⁻¹ := by
  let U : Matrix (Fin D) (Fin D) ℂ := ha.eigenvectorUnitary
  let E := diagonal (fun i => (ha.eigenvalues i : ℂ))
  have hU : Uᴴ * U = 1 := ha.eigenvectorUnitary.property.1
  have hU' : U * Uᴴ = 1 := ha.eigenvectorUnitary.property.2
  have he : A = U*E*Uᴴ := ha.spectral_theorem
  have hs : 1-z • A = U*(1-z • E)*Uᴴ := by
    rw [mul_sub, mul_one, sub_mul, hU', mul_smul_comm, smul_mul_assoc, ← he]
  have hd : 1-z • E = diagonal (fun i => 1-z*(ha.eigenvalues i : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [E,hij]
  rw [hs, Matrix.det_mul_comm, ← Matrix.mul_assoc, hU, one_mul, hd, Matrix.det_diagonal,
    Finset.prod_inv_distrib]

open scoped Matrix.Norms.L2Operator in
theorem small {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) (ha : A.IsHermitian)
    (z : ℂ) (hz : ‖z‖ * opNorm A < 1) (i : Fin D) : ‖z * (ha.eigenvalues i : ℂ)‖ < 1 := by
  let : Nonempty (Fin D) := ⟨i⟩
  have hi : ‖ha.eigenvalues i‖ ≤ opNorm A :=
    spectrum.norm_le_norm_of_mem (ha.eigenvalues_mem_spectrum_real i)
  rw [norm_mul, Complex.norm_real]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi (norm_nonneg _)) hz

end Four

theorem solution (D : ℕ) (A : Matrix (Fin D) (Fin D) ℂ) (hA : A.IsHermitian) (z : ℂ)
    (hz : ‖z‖ * opNorm A < 1) :
    HasSum (fun ℓ : ℕ => z ^ ℓ * (symProjector (Fin D) ℓ * tensorPower ℓ A).trace)
      ((1 - z • A).det)⁻¹ := by
  classical
  rw [Four.det_formula A hA z]
  simp_rw [Four.diagonalize A hA, Four.term]
  exact Four.series (fun i => z * (hA.eigenvalues i : ℂ)) (Four.small A hA z hz)
