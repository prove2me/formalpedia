-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P27.subset_midpoint
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T00:21:16.406177+00:00
-- url     : https://prove2.me/submissions/1985743f-1770-46e6-8db5-8053d450276d

import Definitions.hex_23.hex_7b.Def_QAlgorithms_Papers_Independent_Information100_P27
import Theorems.hex_bb.hex_70.Thm_QAlgorithms_Papers_Independent_Gap48_P20_strongSubadditivity
import Theorems.hex_a3.hex_c1.Thm_QAlgorithms_Papers_Independent_Next46_P40_pure_conditional_entropy_duality

noncomputable section

open scoped Matrix MatrixOrder ComplexConjugate ComplexOrder
open QAlgorithms

namespace QAlgorithms.Papers.Independent.Information100.P27

attribute [local instance] Classical.decEq Classical.propDecidable

private lemma midpoint_of_complement_bounds {n f m : ℕ} {d : Fin n → ℕ}
    (p : Fin m → ℝ) (rho : Fin m → Matrix (Fin f × Config d) (Fin f × Config d) ℂ)
    (hp : ∀ x, 0 ≤ p x)
    (h : ∀ (x : Fin m) (J : Finset (Fin n)),
      vnEntropy (traceLeft (subsetMemory (rho x) J)) +
        vnEntropy (traceLeft (subsetMemory (rho x) Jᶜ)) ≤
      vnEntropy (subsetMemory (rho x) J) + vnEntropy (subsetMemory (rho x) Jᶜ)) :
    subsetPolynomial p rho false (1/2) ≤ subsetPolynomial p rho true (1/2) := by
  have weight (J : Finset (Fin n)) :
      (1/2 : ℝ)^J.card * (1 - 1/2)^(n - J.card) = (1/2 : ℝ)^n := by
    have hcard : J.card ≤ n := by simpa using J.card_le_univ
    rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num, ← pow_add, Nat.add_sub_of_le hcard]
  simp only [subsetPolynomial, Bool.false_eq_true, if_false, if_true, weight, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have pair (J : Finset (Fin n)) :
      subsetEntropy p rho J + subsetEntropy p rho Jᶜ ≤
        subsetMemoryEntropy p rho J + subsetMemoryEntropy p rho Jᶜ := by
    simp only [subsetEntropy, subsetMemoryEntropy, ← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x J) (hp x)
  have total := Finset.sum_le_sum (s := Finset.univ) (fun J _ => pair J)
  simp only [Finset.sum_add_distrib] at total
  let e : Equiv.Perm (Finset (Fin n)) := Function.Involutive.toPerm _ compl_involutive
  change (∑ J, subsetEntropy p rho J) + (∑ J, subsetEntropy p rho (e J)) ≤
    (∑ J, subsetMemoryEntropy p rho J) + (∑ J, subsetMemoryEntropy p rho (e J)) at total
  rw [Equiv.sum_comp e (subsetEntropy p rho), Equiv.sum_comp e (subsetMemoryEntropy p rho)] at total
  linarith only [total]

/-- Split a configuration into its restrictions to a subset and its complement. -/
private def splitConfig {n : ℕ} (d : Fin n → ℕ) (J : Finset (Fin n)) :
    Config d ≃ Subconfig d J × Subconfig d Jᶜ where
  toFun a := (fun i => a i.1, fun i => a i.1)
  invFun a := mergeConfig J a.1 a.2
  left_inv a := by
    funext i
    by_cases hi : i ∈ J <;> simp [mergeConfig, hi]
  right_inv := by
    rintro ⟨a, b⟩
    apply Prod.ext
    · funext i
      exact dif_pos i.property
    · funext i
      exact dif_neg (Finset.mem_compl.mp i.property)

private lemma mergeConfig_compl {n : ℕ} {d : Fin n → ℕ} (J : Finset (Fin n))
    (a : Subconfig d J) (b : Subconfig d Jᶜ) :
    mergeConfig Jᶜ b (fun i => a ⟨i.1, by simpa using i.2⟩) = mergeConfig J a b := by
  funext i
  by_cases hi : i ∈ J <;> simp [mergeConfig, hi]

private lemma trace_relabel {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B)
    (M : Matrix B B ℂ) : (M.submatrix e e).trace = M.trace := by
  exact e.sum_comp (fun b => M b b)

-- Normalize the decidable-equality instance used by the imported entropy formulas.
private def canonicalEntropy {A : Type} [Fintype A] (X : Matrix A A ℂ) : ℝ :=
  @vnEntropy A _ (Classical.decEq A) X

private lemma entropy_eq_canonical {A : Type} [Fintype A] (inst : DecidableEq A)
    (X : Matrix A A ℂ) : @vnEntropy A _ inst X = canonicalEntropy X := by
  unfold canonicalEntropy
  rw [Subsingleton.elim inst (Classical.decEq A)]

private lemma entropy_relabel {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (e : A ≃ B)
    (M : Matrix B B ℂ) (hM : M.IsHermitian) : vnEntropy (M.submatrix e e) = vnEntropy M := by
  let phi : Matrix B B ℂ →⋆ₐ[ℂ] Matrix A A ℂ :=
    { (Matrix.reindexAlgEquiv ℂ ℂ e.symm).toAlgHom with
      map_star' := fun _ => (Matrix.conjTranspose_submatrix _ _ _).symm }
  have hc : Continuous phi := continuous_matrix fun i j => continuous_apply_apply (e i) (e j)
  have hphi : IsSelfAdjoint (phi M) := (hM.submatrix e).isSelfAdjoint
  have he := phi.map_cfc (fun x : ℝ => x * Real.logb 2 x) M
    (by rw [Matrix.IsHermitian.spectrum_real_eq_range_eigenvalues hM]
        exact (Set.finite_range _).continuousOn _) hc hM.isSelfAdjoint hphi
  change (cfc (fun x : ℝ => x * Real.logb 2 x) M).submatrix e e =
    cfc (fun x : ℝ => x * Real.logb 2 x) (M.submatrix e e) at he
  rw [vnEntropy, ← he, trace_relabel, vnEntropy]

private lemma traceRight_density {A B : Type} [Fintype A] [Fintype B]
    (M : Matrix (A × B) (A × B) ℂ) (hM : IsDensityMatrix M) :
    IsDensityMatrix (traceRight M) := by
  constructor
  · have he : traceRight M = ∑ b : B, M.submatrix (fun a => (a,b)) (fun a => (a,b)) := by
      ext i j
      simp [traceRight, Matrix.sum_apply]
    rw [he]
    exact Matrix.posSemidef_sum _ fun b _ => hM.1.submatrix _
  · rw [← hM.2]
    simp [Matrix.trace, traceRight, Fintype.sum_prod_type]

private lemma pureDensity_density {A : Type} [Fintype A] (v : EuclideanSpace ℂ A)
    (hv : ‖v‖ = 1) : IsDensityMatrix (pureDensity v) := by
  constructor
  · exact Matrix.posSemidef_vecMulVec_self_star v.ofLp
  · have h := EuclideanSpace.norm_sq_eq v
    rw [hv, one_pow] at h
    simp only [Matrix.trace, Matrix.diag_apply, pureDensity, Matrix.of_apply,
      Complex.mul_conj, ← Complex.sq_norm, ← Complex.ofReal_sum, ← h, Complex.ofReal_one]


private lemma redistributionMarginal_equiv {X A B : Type} [Fintype X] [Fintype A] [Fintype B]
    (M : Matrix X X ℂ) (e : A × B ≃ X) :
    Gap48.P20.redistributionMarginal M (fun x => (e.symm x).1) (fun x => (e.symm x).2) =
      traceRight (M.submatrix e e) := by
  ext a a'
  let g (x y : X) := if (e.symm x).1 = a ∧ (e.symm y).1 = a' ∧
    (e.symm x).2 = (e.symm y).2 then M x y else 0
  change (∑ x, ∑ y, g x y) = ∑ b, M (e (a,b)) (e (a',b))
  calc
    (∑ x, ∑ y, g x y) = ∑ x : A × B, ∑ y : A × B, g (e x) (e y) := by
      rw [← Equiv.sum_comp e (fun x => ∑ y, g x y)]
      exact Finset.sum_congr rfl fun x _ => (Equiv.sum_comp e (g (e x))).symm
    _ = _ := by
      simp only [g, Equiv.symm_apply_apply, Fintype.sum_prod_type]
      simp [ite_and, Finset.sum_ite_irrel]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single a']
      · rw [Finset.sum_eq_single b]
        · exact (if_pos rfl).trans (if_pos rfl)
        · intro b' _ hb'
          exact (if_pos rfl).trans (if_neg (Ne.symm hb'))
        · simp
      · intro a'' _ ha''
        exact Finset.sum_eq_zero fun b' _ => if_neg ha''
      · simp

/-- Weak monotonicity for the memory register, proved by purifying the state. -/
private lemma weakMonotonicity {M A B : Type} [Fintype M] [Fintype A] [Fintype B]
    [DecidableEq M] [DecidableEq A] [DecidableEq B] [Nonempty M] [Nonempty A] [Nonempty B]
    (rho : Matrix (M × (A × B)) (M × (A × B)) ℂ) (hrho : IsDensityMatrix rho) :
    let left : Matrix (M × A) (M × A) ℂ :=
      Matrix.of fun i j => ∑ b : B, rho (i.1, i.2, b) (j.1, j.2, b)
    let right : Matrix (M × B) (M × B) ℂ :=
      Matrix.of fun i j => ∑ a : A, rho (i.1, a, i.2) (j.1, a, j.2)
    vnEntropy (traceLeft left) + vnEntropy (traceLeft right) ≤
      vnEntropy left + vnEntropy right := by
  intro left right
  -- The purification uses a copy of the input basis as its reference.
  let K := M × (A × B)
  let S : Matrix K K ℂ := CFC.sqrt rho
  have hS : S.IsHermitian := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg rho) |>.isHermitian
  have hsum (i j : K) : ∑ k : K, S i k * conj (S j k) = rho i j := by
    change (S * Sᴴ) i j = rho i j
    rw [hS.eq, CFC.sqrt_mul_sqrt_self rho (Matrix.nonneg_iff_posSemidef.mpr hrho.1)]
  let v : EuclideanSpace ℂ (((A × K) × M) × B) :=
    WithLp.toLp 2 fun t => S (t.1.2, t.1.1.1, t.2) t.1.1.2
  let P := pureDensity v
  have hv : ‖v‖ = 1 := by
    have hsq : (↑(‖v‖ ^ 2) : ℂ) = 1 := by
      rw [EuclideanSpace.norm_sq_eq v, Complex.ofReal_sum]
      simp only [Complex.sq_norm, ← Complex.mul_conj]
      let e : (((A × K) × M) × B) ≃ K × K :=
        { toFun := fun t => ((t.1.2, t.1.1.1, t.2), t.1.1.2)
          invFun := fun t => (((t.1.2.1, t.2), t.1.1), t.1.2.2)
          left_inv := by rintro ⟨⟨⟨a,k⟩,m⟩,b⟩; rfl
          right_inv := by rintro ⟨⟨m,a,b⟩,k⟩; rfl }
      change (∑ t, S (e t).1 (e t).2 * conj (S (e t).1 (e t).2)) = 1
      rw [Equiv.sum_comp e (fun t => S t.1 t.2 * conj (S t.1 t.2)), Fintype.sum_prod_type]
      simp_rw [hsum]
      exact hrho.2
    have hr := congrArg Complex.re hsq
    simp only [Complex.ofReal_re, Complex.one_re] at hr
    nlinarith only [hr, norm_nonneg v]
  have hP : IsDensityMatrix P := pureDensity_density v hv
  -- Trace out B, then put the remaining registers in the order used by SSA.
  let U := traceRight P
  let V := traceRight U
  have hU : IsDensityMatrix U := traceRight_density P hP
  have hV : IsDensityMatrix V := traceRight_density U hU
  let e : M × (K × A) ≃ ((A × K) × M) :=
    { toFun := fun t => ((t.2.2, t.2.1), t.1)
      invFun := fun t => (t.2, t.1.2, t.1.1)
      left_inv := by rintro ⟨m,k,a⟩; rfl
      right_inv := by rintro ⟨⟨a,k⟩,m⟩; rfl }
  let T := U.submatrix e e
  have hT : IsDensityMatrix T := ⟨hU.1.submatrix e, (trace_relabel e U).trans hU.2⟩
  have ssa := Gap48.P20.strongSubadditivity T hT
  have duality := Next46.P40.pure_conditional_entropy_duality v hv
  change vnEntropy (Next46.P40.marginalBC P) - vnEntropy (traceLeft P) =
    -(vnEntropy U - vnEntropy V) at duality
  have hRight : Next46.P40.marginalBC P = right := by
    ext ⟨m,b⟩ ⟨m',b'⟩
    simp only [Next46.P40.marginalBC, Matrix.of_apply, Fintype.sum_prod_type, P, v, pureDensity]
    change (∑ a, ∑ k, S (m,a,b) k * conj (S (m',a,b') k)) = _
    exact Finset.sum_congr rfl fun a _ => hsum (m,a,b) (m',a,b')
  have hB : traceLeft P = traceLeft right := by
    ext b b'
    simp only [traceLeft, Matrix.of_apply, P, v, pureDensity, Fintype.sum_prod_type]
    change (∑ a, ∑ k, ∑ m, S (m,a,b) k * conj (S (m,a,b') k)) =
      ∑ m, ∑ a, rho (m,a,b) (m,a,b')
    calc
      _ = ∑ a, ∑ m, ∑ k, S (m,a,b) k * conj (S (m,a,b') k) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ m, ∑ a, ∑ k, S (m,a,b) k * conj (S (m,a,b') k) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun m _ =>
        Finset.sum_congr rfl fun a _ => hsum (m,a,b) (m,a,b')
  let eMA : (M × A) × K ≃ M × (K × A) :=
    { toFun := fun t => (t.1.1, t.2, t.1.2)
      invFun := fun t => ((t.1, t.2.2), t.2.1)
      left_inv := by rintro ⟨⟨m,a⟩,k⟩; rfl
      right_inv := by rintro ⟨m,k,a⟩; rfl }
  let eKA : (K × A) × M ≃ M × (K × A) := (Equiv.prodComm _ _)
  let eA : A × (M × K) ≃ M × (K × A) :=
    { toFun := fun t => (t.2.1, t.2.2, t.1)
      invFun := fun t => (t.2.2, t.1, t.2.1)
      left_inv := by rintro ⟨a,m,k⟩; rfl
      right_inv := by rintro ⟨m,k,a⟩; rfl }
  have hLeft : traceRight (T.submatrix eMA eMA) = left := by
    ext ⟨m,a⟩ ⟨m',a'⟩
    change (∑ k, ∑ b, S (m,a,b) k * conj (S (m',a',b) k)) =
      ∑ b, rho (m,a,b) (m',a',b)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => hsum (m,a,b) (m',a',b)
  have hKA : traceRight (T.submatrix eKA eKA) =
      V.submatrix (Equiv.prodComm K A) (Equiv.prodComm K A) := rfl
  have hA : traceRight (T.submatrix eA eA) = traceLeft left := by
    ext a a'
    change (∑ t : M × K, ∑ b, S (t.1,a,b) t.2 * conj (S (t.1,a',b) t.2)) =
      ∑ m, ∑ b, rho (m,a,b) (m,a',b)
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => hsum (m,a,b) (m,a',b)
  have hMA' : Gap48.P20.redistributionMarginal T (fun t => (t.1, t.2.2)) (fun t => t.2.1)
      = left := (redistributionMarginal_equiv T eMA).trans hLeft
  have hKA' : Gap48.P20.redistributionMarginal T (fun t => t.2) (fun t => t.1) =
      V.submatrix (Equiv.prodComm K A) (Equiv.prodComm K A) :=
    (redistributionMarginal_equiv T eKA).trans hKA
  have hA' : Gap48.P20.redistributionMarginal T (fun t => t.2.2) (fun t => (t.1, t.2.1))
      = traceLeft left := (redistributionMarginal_equiv T eA).trans hA
  simp only [Gap48.P20.subsystemEntropy, hMA', hKA', hA', entropy_eq_canonical] at ssa
  have hKAEntropy : canonicalEntropy (V.submatrix (Equiv.prodComm K A) (Equiv.prodComm K A)) =
      canonicalEntropy V := by
    simpa only [entropy_eq_canonical] using entropy_relabel (Equiv.prodComm K A) V hV.1.isHermitian
  have hTU : canonicalEntropy T = canonicalEntropy U := by
    simpa only [entropy_eq_canonical] using entropy_relabel e U hU.1.isHermitian
  rw [hKAEntropy, hTU] at ssa
  simp only [hRight, hB, entropy_eq_canonical] at duality
  simp only [entropy_eq_canonical]
  linarith only [ssa, duality]

private lemma subset_entropy_pair {n f : ℕ} (hf : 0 < f)
    (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (rho : Matrix (Fin f × Config d) (Fin f × Config d) ℂ) (hrho : IsDensityMatrix rho)
    (J : Finset (Fin n)) :
    vnEntropy (traceLeft (subsetMemory rho J)) + vnEntropy (traceLeft (subsetMemory rho Jᶜ)) ≤
      vnEntropy (subsetMemory rho J) + vnEntropy (subsetMemory rho Jᶜ) := by
  have : Nonempty (Fin f) := ⟨⟨0, hf⟩⟩
  have : Nonempty (Subconfig d J) := ⟨fun i => ⟨0, hd i.1⟩⟩
  have : Nonempty (Subconfig d Jᶜ) := ⟨fun i => ⟨0, hd i.1⟩⟩
  let e := Equiv.prodCongr (Equiv.refl (Fin f)) (splitConfig d J).symm
  let T := rho.submatrix e e
  have hT : IsDensityMatrix T := ⟨hrho.1.submatrix e, (trace_relabel e rho).trans hrho.2⟩
  have h := weakMonotonicity T hT
  have hRight :
      (Matrix.of fun (i j : Fin f × Subconfig d Jᶜ) =>
        ∑ a : Subconfig d J, T (i.1, a, i.2) (j.1, a, j.2)) = subsetMemory rho Jᶜ := by
    let c : Subconfig d J ≃ Subconfig d Jᶜᶜ :=
      { toFun := fun a i => a ⟨i.1, by simpa using i.2⟩
        invFun := fun a i => a ⟨i.1, by simpa only [compl_compl] using i.2⟩
        left_inv := by intro a; rfl
        right_inv := by intro a; rfl }
    ext ⟨i,b⟩ ⟨j,b'⟩
    change (∑ a : Subconfig d J, rho (i, mergeConfig J a b) (j, mergeConfig J a b')) =
      ∑ a : Subconfig d Jᶜᶜ, rho (i, mergeConfig Jᶜ b a) (j, mergeConfig Jᶜ b' a)
    refine Fintype.sum_equiv c _ _ fun a => ?_
    have hb : mergeConfig Jᶜ b (c a) = mergeConfig J a b := mergeConfig_compl J a b
    have hb' : mergeConfig Jᶜ b' (c a) = mergeConfig J a b' := mergeConfig_compl J a b'
    rw [hb, hb']
  have hLeft :
      (Matrix.of fun (i j : Fin f × Subconfig d J) =>
        ∑ b : Subconfig d Jᶜ, T (i.1, i.2, b) (j.1, j.2, b)) = subsetMemory rho J := rfl
  dsimp only at h
  rw [hLeft, hRight] at h
  exact h

end QAlgorithms.Papers.Independent.Information100.P27

open QAlgorithms.Papers.Independent.Information100.P27 in
/-- The midpoint subset inequality for a classical ensemble with quantum memory. -/
theorem solution {n f m : ℕ} (_hn : 0 < n) (hf : 0 < f)
    (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) (p : Fin m → ℝ)
    (rho : Fin m → Matrix (Fin f × Config d) (Fin f × Config d) ℂ)
    (hp : IsProbability p) (hrho : ∀ x, IsDensityMatrix (rho x)) :
    subsetPolynomial p rho false (1/2) ≤ subsetPolynomial p rho true (1/2) := by
  exact midpoint_of_complement_bounds p rho hp.1 fun x J =>
    subset_entropy_pair hf d hd (rho x) (hrho x) J
