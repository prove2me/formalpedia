-- Prove2me | solution 1 for InfoPotentialQIC.corollary_3_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:00:57.51843+00:00
-- url     : https://prove2.me/submissions/e1bd5491-e05a-40c0-bd83-ef5b8d633788

import Mathlib
import Definitions.hex_8a.hex_dd.Def_InfoPotentialQIC_Protocol
import Theorems.hex_fb.hex_62.Thm_InfoPotentialQIC_theorem_3_5
import Theorems.hex_08.hex_21.Thm_InfoPotentialQIC_lemma_3_4

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC
namespace C37

/-! ### Generalities on states -/

lemma herm_unitary {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 ∧
    (hA.eigenvectorUnitary : Matrix n n ℂ) * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 := by
  constructor
  · rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  · rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _

lemma herm_cfc {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose]
  rfl

lemma vnEntropy_eq {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) :
    vnEntropy ρ = ∑ i, -(hρ.eigenvalues i * Real.logb 2 (hρ.eigenvalues i)) := by
  unfold vnEntropy
  rw [herm_cfc ρ hρ, Matrix.trace_mul_comm, ← Matrix.mul_assoc, (herm_unitary ρ hρ).1,
    Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  simp

lemma vnEntropy_eq_roots {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ)
    (hρ : ρ.IsHermitian) :
    vnEntropy ρ = (ρ.charpoly.roots.map (fun z : ℂ => -(z.re * Real.logb 2 z.re))).sum := by
  rw [hρ.roots_charpoly_eq_eigenvalues, Multiset.map_map, vnEntropy_eq ρ hρ,
    Finset.sum_eq_multiset_sum]
  simp [Function.comp_def]

lemma vnEntropy_submatrix {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (e : m ≃ n) (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) :
    vnEntropy (ρ.submatrix e e) = vnEntropy ρ := by
  have hρ' : (ρ.submatrix e e).IsHermitian := hρ.submatrix e
  rw [vnEntropy_eq_roots _ hρ', vnEntropy_eq_roots _ hρ]
  have h : (ρ.submatrix e e).charpoly = ρ.charpoly := by
    have := Matrix.charpoly_reindex e.symm ρ
    simpa [Matrix.reindex_apply] using this
  rw [h]

lemma ptraceR_eq_sum {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) :
    ptraceR ρ = ∑ b : B, (Matrix.of fun (p : A × B) (a : A) => if p = (a, b) then (1 : ℂ) else 0)ᴴ *
      ρ * (Matrix.of fun (p : A × B) (a : A) => if p = (a, b) then (1 : ℂ) else 0) := by
  ext a a'
  simp [ptraceR, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma ptraceR_posSemidef {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef) : (ptraceR ρ).PosSemidef := by
  rw [ptraceR_eq_sum]
  exact Matrix.posSemidef_sum _ (fun b _ => hρ.conjTranspose_mul_mul_same _)

lemma ptraceL_eq {A B : Type} [Fintype A] [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) :
    ptraceL ρ = ptraceR (ρ.submatrix (Equiv.prodComm B A) (Equiv.prodComm B A)) := by
  ext b b'
  simp [ptraceL, ptraceR]

lemma traceC_eq {T K C : Type} [Fintype C]
    (ω : Matrix (T × (K × C)) (T × (K × C)) ℂ) :
    traceC ω = ptraceR (ω.submatrix (Equiv.prodAssoc T K C) (Equiv.prodAssoc T K C)) := by
  ext tk tk'
  simp [traceC, ptraceR]

lemma trace_submatrix {n m : Type} [Fintype n] [Fintype m] (e : m ≃ n) (ρ : Matrix n n ℂ) :
    (ρ.submatrix e e).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => ρ i i)

lemma density_submatrix {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (e : m ≃ n) (ρ : Matrix n n ℂ) (hρ : IsDensity ρ) : IsDensity (ρ.submatrix e e) :=
  ⟨hρ.1.submatrix e, by rw [trace_submatrix]; exact hρ.2⟩

lemma density_ptraceR {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensity ρ) : IsDensity (ptraceR ρ) := by
  refine ⟨ptraceR_posSemidef ρ hρ.1, ?_⟩
  rw [← hρ.2]
  simp [ptraceR, Matrix.trace, Fintype.sum_prod_type]

lemma density_ptraceL {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensity ρ) : IsDensity (ptraceL ρ) := by
  rw [ptraceL_eq]
  exact density_ptraceR _ (density_submatrix _ ρ hρ)

lemma density_traceC {T K C : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    [Fintype C] [DecidableEq C]
    (ω : Matrix (T × (K × C)) (T × (K × C)) ℂ) (hω : IsDensity ω) : IsDensity (traceC ω) := by
  rw [traceC_eq]
  exact density_ptraceR _ (density_submatrix _ ω hω)

/-- strong subadditivity, from Theorem 3.5 -/
lemma cmi_nonneg {T K C : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    [Fintype C] [DecidableEq C] (ω : Matrix (T × (K × C)) (T × (K × C)) ℂ) (hω : IsDensity ω) :
    0 ≤ condMutualInfo ω := by
  have hne : Nonempty T := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : ω.trace = 0 := by simp [Matrix.trace]
    rw [hω.2] at h0
    exact one_ne_zero h0
  have hcard : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  set α : Matrix T T ℂ := diagonal (fun _ => (((Fintype.card T : ℝ)⁻¹ : ℝ) : ℂ)) with hαdef
  have hα : IsPosDefDensity α := by
    refine ⟨?_, ?_⟩
    · rw [hαdef, Matrix.posDef_diagonal_iff]
      intro i
      have : (0 : ℝ) < (Fintype.card T : ℝ)⁻¹ := inv_pos.mpr hcard
      exact_mod_cast this
    · rw [hαdef, Matrix.trace_diagonal]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      push_cast
      field_simp
  have := theorem_3_5 α hα ω hω
  linarith [this.1, this.2]

/-- `reduce ψ = M Mᴴ` -/
lemma reduce_posSemidef {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (ψ : I × J → ℂ) : (reduce ψ).PosSemidef := by
  have h : reduce ψ = (Matrix.of fun i j => ψ (i, j)) * (Matrix.of fun i j => ψ (i, j))ᴴ := by
    ext i i'
    simp [reduce, Matrix.mul_apply]
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose _

lemma reduce_density {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (ψ : I × J → ℂ) (hψ : IsUnitVec ψ) : IsDensity (reduce ψ) := by
  refine ⟨reduce_posSemidef ψ, ?_⟩
  unfold IsUnitVec at hψ
  simp only [Matrix.trace, Matrix.diag, reduce]
  rw [← Fintype.sum_prod_type' (fun i j => ψ (i, j) * conj (ψ (i, j)))]
  have : ∀ p : I × J, ψ p * conj (ψ p) = ((‖ψ p‖ ^ 2 : ℝ) : ℂ) := by
    intro p
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [this]
  rw [← Complex.ofReal_sum, hψ, Complex.ofReal_one]

/-- isometry invariance of the potential under a relabelling of `K` -/
lemma infoPotential_reindexK {T K K' : Type} [Fintype T] [DecidableEq T] [Fintype K]
    [DecidableEq K] [Fintype K'] [DecidableEq K'] (α : Matrix T T ℂ) (hα : IsPosDefDensity α)
    (e : K' ≃ K) (ρ : Matrix (T × K) (T × K) ℂ) (hρ : IsDensity ρ) :
    infoPotential α (ρ.submatrix (Prod.map id e) (Prod.map id e)) = infoPotential α ρ := by
  set P : Matrix K' K ℂ := Matrix.of fun k' k => if e k' = k then 1 else 0 with hPdef
  have hP : IsIsometry P := by
    unfold IsIsometry
    ext k1 k2
    simp only [hPdef, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [← Equiv.sum_comp e.symm]
    simp [apply_ite, ite_and, eq_comm]
  have h := lemma_3_4 α hα P hP ρ hρ
  rw [← h]
  congr 1
  ext ⟨t, k'⟩ ⟨t2, k2'⟩
  simp only [hPdef, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
    Matrix.of_apply, Matrix.one_apply, Matrix.submatrix_apply, Prod.map, id,
    Fintype.sum_prod_type]
  simp [apply_ite, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']



/-! ### Vectors and `reduce` -/

lemma unit_comp {α β : Type} [Fintype α] [Fintype β] (e : β ≃ α) (ψ : α → ℂ) (h : IsUnitVec ψ) :
    IsUnitVec (fun p => ψ (e p)) := by
  unfold IsUnitVec at *
  rw [Equiv.sum_comp e (fun a => ‖ψ a‖ ^ 2)]
  exact h

lemma sum_normSq_eq_trace {I J : Type} [Fintype I] [Fintype J] (ψ : I × J → ℂ) :
    ∑ p, ‖ψ p‖ ^ 2 = ((reduce ψ).trace).re := by
  simp only [Matrix.trace, Matrix.diag, reduce, Complex.re_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma reduce_isometry {I J J' : Type} [Fintype J] [Fintype J'] [DecidableEq J]
    (ψ : I × J → ℂ) (V : Matrix J' J ℂ) (hV : Vᴴ * V = 1) :
    reduce (fun p : I × J' => ∑ j, V p.2 j * ψ (p.1, j)) = reduce ψ := by
  ext i i'
  have hVV : ∀ j k, ∑ j', V j' j * conj (V j' k) = if k = j then 1 else 0 := by
    intro j k
    have := congrFun (congrFun hV k) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun j' _ => ?_)
    simp [mul_comm]
  show ∑ j', (∑ j, V j' j * ψ (i, j)) * conj (∑ k, V j' k * ψ (i', k)) =
    ∑ j, ψ (i, j) * conj (ψ (i', j))
  calc ∑ j', (∑ j, V j' j * ψ (i, j)) * conj (∑ k, V j' k * ψ (i', k))
      = ∑ j', ∑ j, ∑ k, (V j' j * conj (V j' k)) * (ψ (i, j) * conj (ψ (i', k))) := by
        refine Finset.sum_congr rfl (fun j' _ => ?_)
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [map_mul]; ring
    _ = ∑ j, ∑ k, (∑ j', V j' j * conj (V j' k)) * (ψ (i, j) * conj (ψ (i', k))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.sum_mul]
    _ = ∑ j, ψ (i, j) * conj (ψ (i', j)) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [hVV, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq']
        simp

lemma unit_isometry {I J J' : Type} [Fintype I] [Fintype J] [Fintype J'] [DecidableEq J]
    (ψ : I × J → ℂ) (hψ : IsUnitVec ψ) (V : Matrix J' J ℂ) (hV : Vᴴ * V = 1) :
    IsUnitVec (fun p : I × J' => ∑ j, V p.2 j * ψ (p.1, j)) := by
  unfold IsUnitVec at *
  rw [sum_normSq_eq_trace, reduce_isometry ψ V hV, ← sum_normSq_eq_trace]
  exact hψ

/-! ### The global vector of a (pure image of a) safe protocol -/

/-- `Σ √μ(x,y) |x y⟩_R |x⟩|y⟩ |F x y⟩` with the input registers identified by `eA`, `eB`. -/
noncomputable def gvec {X Y : Type} [DecidableEq X] [DecidableEq Y] {A B : Reg} (μ : X × Y → ℝ) (F : X → Y → A × B → ℂ)
    {A' B' : Reg} (eA : A' ≃ X × A) (eB : B' ≃ Y × B) : (X × Y) × (A' × B') → ℂ :=
  fun p => if (eA p.2.1).1 = p.1.1 ∧ (eB p.2.2).1 = p.1.2 then
    (Real.sqrt (μ p.1) : ℂ) * F p.1.1 p.1.2 ((eA p.2.1).2, (eB p.2.2).2) else 0

lemma gvec_unit {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {A B : Reg}
    (μ : X × Y → ℝ) (hμ : IsDist μ) (F : X → Y → A × B → ℂ) (hF : ∀ x y, IsUnitVec (F x y))
    {A' B' : Reg} (eA : A' ≃ X × A) (eB : B' ≃ Y × B) : IsUnitVec (gvec μ F eA eB) := by
  unfold IsUnitVec
  rw [Fintype.sum_prod_type]
  have h : ∀ r : X × Y, ∑ q : A' × B', ‖gvec μ F eA eB (r, q)‖ ^ 2 = μ r := by
    intro r
    rw [← Equiv.sum_comp (eA.symm.prodCongr eB.symm)]
    simp only [Equiv.prodCongr_apply, Prod.map, gvec, Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    have h1 : ∀ (x : X) (a : A) (y : Y) (b : B),
        ‖(if x = r.1 ∧ y = r.2 then (Real.sqrt (μ r) : ℂ) * F r.1 r.2 (a, b) else 0)‖ ^ 2 =
        if x = r.1 ∧ y = r.2 then μ r * ‖F r.1 r.2 (a, b)‖ ^ 2 else 0 := by
      intro x a y b
      split_ifs
      · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (hμ.1 r)]
      · simp
    simp only [h1]
    rw [Finset.sum_eq_single r.1 (by intro x _ hx; simp [hx]) (by simp)]
    simp only [true_and]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single r.2 (by intro y _ hy; simp [hy]) (by simp)]
    simp only [if_true]
    have e : ∑ a, ∑ b, μ r * ‖F r.1 r.2 (a, b)‖ ^ 2 = μ r * ∑ a, ∑ b, ‖F r.1 r.2 (a, b)‖ ^ 2 := by
      simp only [Finset.mul_sum]
    rw [e]
    have := hF r.1 r.2
    unfold IsUnitVec at this
    rw [Fintype.sum_prod_type] at this
    rw [this, mul_one]
  simp only [h]
  exact hμ.2



/-! ### Protocol bookkeeping -/

section
variable {X Y O : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

lemma cohTK_density {A B : Reg} (μ : X × Y → ℝ) (hμ : IsDist μ) (F : X → Y → A × B → ℂ)
    (hF : ∀ x y, IsUnitVec (F x y)) : IsDensity (Steps.cohTK μ F) := by
  unfold Steps.cohTK
  apply reduce_density
  have h0 := gvec_unit μ hμ F hF (Equiv.refl (Reg.of (X × A))) (Equiv.refl (Reg.of (Y × B)))
  let e : (X × (Y × (Y × B))) × (X × A) ≃ (X × Y) × ((Reg.of (X × A)) × (Reg.of (Y × B))) :=
    { toFun := fun p => ((p.1.1, p.1.2.1), (p.2, p.1.2.2))
      invFun := fun q => ((q.1.1, (q.1.2, q.2.2)), q.2.1)
      left_inv := fun p => rfl
      right_inv := fun q => rfl }
  have h1 := unit_comp e _ h0
  unfold IsUnitVec at h1 ⊢
  convert h1 using 2 with p
  simp only [gvec, e]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

lemma unit_alice {A B W : Reg} (q : ℕ) (U : Matrix (W × Fin (2 ^ q)) A ℂ) (hU : IsIsometry U)
    (f : A × B → ℂ) (hf : IsUnitVec f) :
    IsUnitVec (fun p : W × (Reg.of (B × Fin (2 ^ q))) => ∑ a, U (p.1, p.2.2) a * f (a, p.2.1)) := by
  have h1 : IsUnitVec (fun p : B × A => f (p.2, p.1)) := by
    unfold IsUnitVec at hf ⊢
    rw [← hf]
    exact Equiv.sum_comp (Equiv.prodComm B A) (fun p => ‖f p‖ ^ 2)
  have h2 := unit_isometry (fun p : B × A => f (p.2, p.1)) h1 U hU
  unfold IsUnitVec at h2 ⊢
  rw [← h2]
  let e2 : W × (Reg.of (B × Fin (2 ^ q))) ≃ B × (W × Fin (2 ^ q)) :=
    { toFun := fun p => (p.2.1, (p.1, p.2.2))
      invFun := fun q => (q.2.1, (q.1, q.2.2))
      left_inv := fun p => rfl
      right_inv := fun q => rfl }
  exact Equiv.sum_comp e2 (fun p : B × (W × Fin (2 ^ q)) => ‖∑ j, U p.2 j * f (j, p.1)‖ ^ 2)

lemma unit_bob {A B W : Reg} (q : ℕ) (U : Matrix (W × Fin (2 ^ q)) B ℂ) (hU : IsIsometry U)
    (f : A × B → ℂ) (hf : IsUnitVec f) :
    IsUnitVec (fun p : (Reg.of (A × Fin (2 ^ q))) × W => ∑ b, U (p.2, p.1.2) b * f (p.1.1, b)) := by
  have h2 := unit_isometry f hf U hU
  unfold IsUnitVec at h2 ⊢
  rw [← h2]
  let e2 : (Reg.of (A × Fin (2 ^ q))) × W ≃ A × (W × Fin (2 ^ q)) :=
    { toFun := fun p => (p.1.1, (p.2, p.1.2))
      invFun := fun q => ((q.1, q.2.2), q.2.1)
      left_inv := fun p => rfl
      right_inv := fun q => rfl }
  exact Equiv.sum_comp e2 (fun p : A × (W × Fin (2 ^ q)) => ‖∑ j, U p.2 j * f (p.1, j)‖ ^ 2)

/-- the Alice-increment sum of a list of controlled steps -/
noncomputable def aliceInc (α : Matrix X X ℂ) (μ : X × Y → ℝ) {A B : Reg}
    (s : Steps X Y O A B) (F : X → Y → A × B → ℂ) : ℝ :=
  ∑ i ∈ Finset.range s.numMessages, if s.senders.getD i false then
    (s.potentials α μ F).getD (i + 1) 0 - (s.potentials α μ F).getD i 0 else 0

lemma potentials_head (α : Matrix X X ℂ) (μ : X × Y → ℝ) {A B : Reg} (s : Steps X Y O A B)
    (F : X → Y → A × B → ℂ) :
    (s.potentials α μ F).getD 0 0 = infoPotential α (Steps.cohTK μ F) := by
  cases s <;> rfl

lemma aliceInc_done (α : Matrix X X ℂ) (μ : X × Y → ℝ) {A B : Reg} (E : Y → O → Matrix B B ℂ)
    (F : X → Y → A × B → ℂ) : aliceInc α μ (Steps.done (A := A) E) F = 0 := by
  simp [aliceInc, Steps.numMessages]

lemma aliceInc_alice (α : Matrix X X ℂ) (μ : X × Y → ℝ) {A B : Reg} (W : Reg) (q : ℕ)
    (U : X → Matrix (W × Fin (2 ^ q)) A ℂ) (rest : Steps X Y O W (Reg.of (B × Fin (2 ^ q))))
    (F : X → Y → A × B → ℂ) :
    aliceInc α μ (Steps.alice W q U rest) F =
      (infoPotential α (Steps.cohTK μ (fun x y (p : W × (Reg.of (B × Fin (2 ^ q)))) =>
        ∑ a, U x (p.1, p.2.2) a * F x y (a, p.2.1))) -
        infoPotential α (Steps.cohTK μ F)) +
      aliceInc α μ rest (fun x y (p : W × (Reg.of (B × Fin (2 ^ q)))) =>
        ∑ a, U x (p.1, p.2.2) a * F x y (a, p.2.1)) := by
  unfold aliceInc
  rw [show (Steps.alice W q U rest).numMessages = rest.numMessages + 1 from rfl,
    Finset.sum_range_succ', add_comm]
  congr 1
  simp only [Steps.senders, List.getD_cons_zero, if_true, Steps.potentials,
    List.getD_cons_succ]
  rw [potentials_head]

lemma aliceInc_bob (α : Matrix X X ℂ) (μ : X × Y → ℝ) {A B : Reg} (W : Reg) (q : ℕ)
    (U : Y → Matrix (W × Fin (2 ^ q)) B ℂ) (rest : Steps X Y O (Reg.of (A × Fin (2 ^ q))) W)
    (F : X → Y → A × B → ℂ) :
    aliceInc α μ (Steps.bob W q U rest) F =
      aliceInc α μ rest (fun x y (p : (Reg.of (A × Fin (2 ^ q))) × W) =>
        ∑ b, U y (p.2, p.1.2) b * F x y (p.1.1, b)) := by
  unfold aliceInc
  rw [show (Steps.bob W q U rest).numMessages = rest.numMessages + 1 from rfl,
    Finset.sum_range_succ']
  simp only [Steps.senders, List.getD_cons_zero, List.getD_cons_succ, Steps.potentials]
  simp

end



section
variable {X Y O : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

lemma alice_qic {A B : Reg} (W : Reg) (q : ℕ) (U : X → Matrix (W × Fin (2 ^ q)) A ℂ)
    (rest : Steps X Y O W (Reg.of (B × Fin (2 ^ q)))) (μ : X × Y → ℝ) (F : X → Y → A × B → ℂ)
    {A' B' : Reg} (eA : A' ≃ X × A) (eB : B' ≃ Y × B) :
    ((Steps.alice W q U rest).toPure A' B' eA eB).qicTerms (R := X × Y) (gvec μ F eA eB) =
      condMutualInfo (T := X × Y) (K := B') (C := Fin (2 ^ q))
        (reduce (fun p : ((X × Y) × (B' × Fin (2 ^ q))) × (Reg.of (X × W)) =>
          gvec (A := W) (B := Reg.of (B × Fin (2 ^ q))) (A' := Reg.of (X × W))
            (B' := Reg.of (B' × Fin (2 ^ q))) μ (fun x y (p : W × (Reg.of (B × Fin (2 ^ q)))) =>
              ∑ a, U x (p.1, p.2.2) a * F x y (a, p.2.1))
            (Equiv.refl (Reg.of (X × W)))
            ((Equiv.prodCongr eB (Equiv.refl (Fin (2 ^ q)))).trans
              (Equiv.prodAssoc Y B (Fin (2 ^ q)))) (p.1.1, (p.2, p.1.2)))) ::
      (rest.toPure (Reg.of (X × W)) (Reg.of (B' × Fin (2 ^ q))) (Equiv.refl _)
        ((Equiv.prodCongr eB (Equiv.refl (Fin (2 ^ q)))).trans
          (Equiv.prodAssoc Y B (Fin (2 ^ q))))).qicTerms (R := X × Y)
        (gvec (A := W) (B := Reg.of (B × Fin (2 ^ q))) (A' := Reg.of (X × W))
            (B' := Reg.of (B' × Fin (2 ^ q))) μ (fun x y (p : W × (Reg.of (B × Fin (2 ^ q)))) =>
              ∑ a, U x (p.1, p.2.2) a * F x y (a, p.2.1))
            (Equiv.refl (Reg.of (X × W)))
            ((Equiv.prodCongr eB (Equiv.refl (Fin (2 ^ q)))).trans
              (Equiv.prodAssoc Y B (Fin (2 ^ q))))) := by
  have hΦ : (fun p : (X × Y) × ((Reg.of (X × W)) × (Reg.of (B' × Fin (2 ^ q)))) =>
      ∑ a : A', (if p.2.1.1 = (eA a).1 then U p.2.1.1 (p.2.1.2, p.2.2.2) (eA a).2 else 0) *
        gvec μ F eA eB (p.1, (a, p.2.2.1))) =
      gvec (A := W) (B := Reg.of (B × Fin (2 ^ q))) (A' := Reg.of (X × W))
            (B' := Reg.of (B' × Fin (2 ^ q))) μ (fun x y (p : W × (Reg.of (B × Fin (2 ^ q)))) =>
              ∑ a, U x (p.1, p.2.2) a * F x y (a, p.2.1))
            (Equiv.refl (Reg.of (X × W)))
            ((Equiv.prodCongr eB (Equiv.refl (Fin (2 ^ q)))).trans
              (Equiv.prodAssoc Y B (Fin (2 ^ q)))) := by
    funext ⟨⟨x0, y0⟩, ⟨⟨x1, w⟩, ⟨b', c⟩⟩⟩
    simp only [gvec]
    rw [← Equiv.sum_comp eA.symm]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
      Equiv.prodAssoc_apply]
    by_cases hx : x1 = x0
    · subst hx
      rw [Finset.sum_eq_single x1 (by intro x _ hx'; simp [Ne.symm hx']) (by simp)]
      by_cases hy : (eB b').1 = y0
      · simp only [hy, if_true, and_self, true_and]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        ring
      · simp [hy]
    · rw [if_neg (by tauto)]
      refine Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun a _ => ?_))
      by_cases h1 : x1 = x
      · subst h1; simp [hx]
      · simp [h1]
  rw [← hΦ]
  rfl

lemma bob_qic {A B : Reg} (W : Reg) (q : ℕ) (U : Y → Matrix (W × Fin (2 ^ q)) B ℂ)
    (rest : Steps X Y O (Reg.of (A × Fin (2 ^ q))) W) (μ : X × Y → ℝ) (F : X → Y → A × B → ℂ)
    {A' B' : Reg} (eA : A' ≃ X × A) (eB : B' ≃ Y × B) :
    ((Steps.bob W q U rest).toPure A' B' eA eB).qicTerms (R := X × Y) (gvec μ F eA eB) =
      condMutualInfo (T := X × Y) (K := A') (C := Fin (2 ^ q))
        (reduce (fun p : ((X × Y) × (A' × Fin (2 ^ q))) × (Reg.of (Y × W)) =>
          gvec (A := Reg.of (A × Fin (2 ^ q))) (B := W) (A' := Reg.of (A' × Fin (2 ^ q)))
            (B' := Reg.of (Y × W)) μ (fun x y (p : (Reg.of (A × Fin (2 ^ q))) × W) =>
              ∑ b, U y (p.2, p.1.2) b * F x y (p.1.1, b))
            ((Equiv.prodCongr eA (Equiv.refl (Fin (2 ^ q)))).trans
              (Equiv.prodAssoc X A (Fin (2 ^ q))))
            (Equiv.refl (Reg.of (Y × W))) (p.1.1, ((p.1.2.1, p.1.2.2), p.2)))) ::
      (rest.toPure (Reg.of (A' × Fin (2 ^ q))) (Reg.of (Y × W))
        ((Equiv.prodCongr eA (Equiv.refl (Fin (2 ^ q)))).trans
          (Equiv.prodAssoc X A (Fin (2 ^ q)))) (Equiv.refl _)).qicTerms (R := X × Y)
        (gvec (A := Reg.of (A × Fin (2 ^ q))) (B := W) (A' := Reg.of (A' × Fin (2 ^ q)))
            (B' := Reg.of (Y × W)) μ (fun x y (p : (Reg.of (A × Fin (2 ^ q))) × W) =>
              ∑ b, U y (p.2, p.1.2) b * F x y (p.1.1, b))
            ((Equiv.prodCongr eA (Equiv.refl (Fin (2 ^ q)))).trans
              (Equiv.prodAssoc X A (Fin (2 ^ q))))
            (Equiv.refl (Reg.of (Y × W)))) := by
  have hΦ : (fun p : (X × Y) × ((Reg.of (A' × Fin (2 ^ q))) × (Reg.of (Y × W))) =>
      ∑ b : B', (if p.2.2.1 = (eB b).1 then U p.2.2.1 (p.2.2.2, p.2.1.2) (eB b).2 else 0) *
        gvec μ F eA eB (p.1, (p.2.1.1, b))) =
      gvec (A := Reg.of (A × Fin (2 ^ q))) (B := W) (A' := Reg.of (A' × Fin (2 ^ q)))
            (B' := Reg.of (Y × W)) μ (fun x y (p : (Reg.of (A × Fin (2 ^ q))) × W) =>
              ∑ b, U y (p.2, p.1.2) b * F x y (p.1.1, b))
            ((Equiv.prodCongr eA (Equiv.refl (Fin (2 ^ q)))).trans
              (Equiv.prodAssoc X A (Fin (2 ^ q))))
            (Equiv.refl (Reg.of (Y × W))) := by
    funext ⟨⟨x0, y0⟩, ⟨⟨a', c⟩, ⟨y1, w⟩⟩⟩
    simp only [gvec]
    rw [← Equiv.sum_comp eB.symm]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
      Equiv.prodAssoc_apply]
    by_cases hy : y1 = y0
    · subst hy
      rw [Finset.sum_eq_single y1 (by intro y _ hy'; simp [Ne.symm hy']) (by simp)]
      by_cases hx : (eA a').1 = x0
      · simp only [hx, if_true, and_self, and_true]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        ring
      · simp [hx]
    · rw [if_neg (by tauto)]
      refine Finset.sum_eq_zero (fun y _ => Finset.sum_eq_zero (fun b _ => ?_))
      by_cases h1 : y1 = y
      · subst h1; simp [hy]
      · simp [h1]
  rw [← hΦ]
  rfl

lemma cohInit_eq (P : SafeProtocol X Y O) (μ : X × Y → ℝ) :
    P.toPure.cohInit μ = gvec μ (fun _ _ => P.θ) (Equiv.refl (Reg.of (X × P.A0)))
      (Equiv.refl (Reg.of (Y × P.B0))) := by
  funext p
  simp only [PureProtocol.cohInit, gvec, SafeProtocol.toPure]
  rfl

end



/-- chain rule + strong subadditivity: `I(X : C | K) ≤ I(XY : C | B')` when `K ≅ Y × B'` -/
lemma chain_rule {X Y B' C K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype B'] [DecidableEq B'] [Fintype C] [DecidableEq C] [Fintype K] [DecidableEq K]
    (τ : Matrix ((X × Y) × (B' × C)) ((X × Y) × (B' × C)) ℂ) (hτ : IsDensity τ)
    (eK : K ≃ Y × B') :
    condMutualInfo (τ.submatrix
      (fun i : X × (K × C) => ((i.1, (eK i.2.1).1), ((eK i.2.1).2, i.2.2)))
      (fun i : X × (K × C) => ((i.1, (eK i.2.1).1), ((eK i.2.1).2, i.2.2)))) ≤
      condMutualInfo τ := by
  let g : X × (K × C) ≃ (X × Y) × (B' × C) :=
    { toFun := fun i => ((i.1, (eK i.2.1).1), ((eK i.2.1).2, i.2.2))
      invFun := fun j => (j.1.1, (eK.symm (j.1.2, j.2.1), j.2.2))
      left_inv := fun i => by simp
      right_inv := fun j => by simp }
  let g0 : X × K ≃ (X × Y) × B' :=
    { toFun := fun i => ((i.1, (eK i.2).1), (eK i.2).2)
      invFun := fun j => (j.1.1, eK.symm (j.1.2, j.2))
      left_inv := fun i => by simp
      right_inv := fun j => by simp }
  let g1 : K × C ≃ Y × (B' × C) :=
    { toFun := fun i => ((eK i.1).1, ((eK i.1).2, i.2))
      invFun := fun j => (eK.symm (j.1, j.2.1), j.2.2)
      left_inv := fun i => by simp
      right_inv := fun j => by simp }
  let a : X × (Y × (B' × C)) ≃ (X × Y) × (B' × C) := (Equiv.prodAssoc X Y (B' × C)).symm
  set ν := ptraceL (τ.submatrix a a) with hνdef
  have hν : IsDensity ν := density_ptraceL _ (density_submatrix a τ hτ)
  have hτC : IsDensity (traceC τ) := density_traceC τ hτ
  have hνC : IsDensity (traceC ν) := density_traceC ν hν
  have e1 : traceC (τ.submatrix g g) = (traceC τ).submatrix g0 g0 := by
    ext i i'; simp [traceC, g, g0]
  have e2 : ptraceL (τ.submatrix g g) = ν.submatrix g1 g1 := by
    ext i i'; simp [ptraceL, hνdef, g, g1, a]
  have e3 : ptraceR (ptraceL (τ.submatrix g g)) = (traceC ν).submatrix eK eK := by
    ext i i'; simp [ptraceR, ptraceL, traceC, hνdef, g, a]
  have e4 : ptraceL ν = ptraceL τ := by
    ext i i'; simp [ptraceL, hνdef, a, Fintype.sum_prod_type]; exact Finset.sum_comm
  have hS1 : vnEntropy (τ.submatrix g g) = vnEntropy τ := vnEntropy_submatrix g τ hτ.1.isHermitian
  have hS2 : vnEntropy (traceC (τ.submatrix g g)) = vnEntropy (traceC τ) := by
    rw [e1]; exact vnEntropy_submatrix g0 _ hτC.1.isHermitian
  have hS3 : vnEntropy (ptraceL (τ.submatrix g g)) = vnEntropy ν := by
    rw [e2]; exact vnEntropy_submatrix g1 _ hν.1.isHermitian
  have hS4 : vnEntropy (ptraceR (ptraceL (τ.submatrix g g))) = vnEntropy (traceC ν) := by
    rw [e3]; exact vnEntropy_submatrix eK _ hνC.1.isHermitian
  have hssa := cmi_nonneg ν hν
  have hg : (fun i : X × (K × C) => ((i.1, (eK i.2.1).1), ((eK i.2.1).2, i.2.2))) = ⇑g := rfl
  rw [hg]
  unfold condMutualInfo at hssa ⊢
  rw [hS1, hS2, hS3, hS4]
  rw [e4] at hssa
  linarith



lemma traceC_reduce_submatrix {T K K' C J : Type} [Fintype C] [Fintype J]
    (φ : (T × K') × J → ℂ) (e : K × C ≃ K') :
    traceC ((reduce φ).submatrix (Prod.map id e) (Prod.map id e)) =
      reduce (fun p : (T × K) × (C × J) => φ ((p.1.1, e (p.1.2, p.2.1)), p.2.2)) := by
  ext i i'
  simp [traceC, reduce, Fintype.sum_prod_type]

section
variable {X Y O : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

lemma isometry_V {A W : Reg} (q : ℕ) (U : X → Matrix (W × Fin (2 ^ q)) A ℂ)
    (hU : ∀ x, IsIsometry (U x)) :
    (Matrix.of fun (j : Fin (2 ^ q) × (X × W)) (k : X × A) =>
      if j.2.1 = k.1 then U k.1 (j.2.2, j.1) k.2 else 0)ᴴ *
    (Matrix.of fun (j : Fin (2 ^ q) × (X × W)) (k : X × A) =>
      if j.2.1 = k.1 then U k.1 (j.2.2, j.1) k.2 else 0) = 1 := by
  ext ⟨k1, k2⟩ ⟨k1', k2'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases h : k1 = k1'
  · subst h
    have hk := congrFun (congrFun (hU k1) k2) k2'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] at hk
    have e : ∀ (c : Fin (2 ^ q)) (x : X) (w : W), star (if x = k1 then U k1 (w, c) k2 else 0) *
        (if x = k1 then U k1 (w, c) k2' else 0) =
        if x = k1 then star (U k1 (w, c) k2) * U k1 (w, c) k2' else 0 := by
      intro c x w; split_ifs <;> simp
    simp only [e]
    rw [show (∑ c : Fin (2 ^ q), ∑ x : X, ∑ w : W,
        if x = k1 then star (U k1 (w, c) k2) * U k1 (w, c) k2' else 0) =
        ∑ c : Fin (2 ^ q), ∑ w : W, star (U k1 (w, c) k2) * U k1 (w, c) k2' from
      Finset.sum_congr rfl (fun c _ => by
        rw [Finset.sum_eq_single k1 (fun y _ hy => by simp [hy]) (by simp)]
        simp)]
    rw [Finset.sum_comm, hk]
    simp [Matrix.one_apply]
  · have h0 : ∀ c w x, (star (if x = k1 then U k1 (w, c) k2 else 0)) *
        (if x = k1' then U k1' (w, c) k2' else 0) = 0 := by
      intro c w x
      by_cases hx : x = k1
      · subst hx; simp [h]
      · simp [hx]
    simp only [h0, Finset.sum_const_zero]
    simp [Matrix.one_apply, h]

end



section
variable {X Y O : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

lemma alice_core {A B : Reg} (W : Reg) (q : ℕ) (U : X → Matrix (W × Fin (2 ^ q)) A ℂ)
    (hU : ∀ x, IsIsometry (U x)) (α : Matrix X X ℂ) (hα : IsPosDefDensity α)
    (μ : X × Y → ℝ) (hμ : IsDist μ) (F : X → Y → A × B → ℂ) (hF : ∀ x y, IsUnitVec (F x y))
    {B' : Reg} (eB : B' ≃ Y × B) :
    0 ≤ infoPotential α (Steps.cohTK μ (fun x y (p : W × (Reg.of (B × Fin (2 ^ q)))) =>
        ∑ a, U x (p.1, p.2.2) a * F x y (a, p.2.1))) - infoPotential α (Steps.cohTK μ F) ∧
    infoPotential α (Steps.cohTK μ (fun x y (p : W × (Reg.of (B × Fin (2 ^ q)))) =>
        ∑ a, U x (p.1, p.2.2) a * F x y (a, p.2.1))) - infoPotential α (Steps.cohTK μ F) ≤
      9 / 2 * condMutualInfo (T := X × Y) (K := B') (C := Fin (2 ^ q))
        (reduce (fun p : ((X × Y) × (B' × Fin (2 ^ q))) × (Reg.of (X × W)) =>
          gvec (A := W) (B := Reg.of (B × Fin (2 ^ q))) (A' := Reg.of (X × W))
            (B' := Reg.of (B' × Fin (2 ^ q))) μ (fun x y (p : W × (Reg.of (B × Fin (2 ^ q)))) =>
              ∑ a, U x (p.1, p.2.2) a * F x y (a, p.2.1))
            (Equiv.refl (Reg.of (X × W)))
            ((Equiv.prodCongr eB (Equiv.refl (Fin (2 ^ q)))).trans
              (Equiv.prodAssoc Y B (Fin (2 ^ q)))) (p.1.1, (p.2, p.1.2)))) := by
  have hF' : ∀ x y, IsUnitVec ((fun x y (p : W × (Reg.of (B × Fin (2 ^ q)))) =>
      ∑ a, U x (p.1, p.2.2) a * F x y (a, p.2.1)) x y) :=
    fun x y => unit_alice q (U x) (hU x) (F x y) (hF x y)
  have hωc := cohTK_density μ hμ _ hF'
  let eK : (Y × (Y × B)) × Fin (2 ^ q) ≃ Y × (Y × (Reg.of (B × Fin (2 ^ q)))) :=
    { toFun := fun k => (k.1.1, (k.1.2.1, (k.1.2.2, k.2)))
      invFun := fun k => ((k.1, (k.2.1, k.2.2.1)), k.2.2.2)
      left_inv := fun k => rfl
      right_inv := fun k => rfl }
  set ω := (Steps.cohTK μ (fun x y (p : W × (Reg.of (B × Fin (2 ^ q)))) =>
      ∑ a, U x (p.1, p.2.2) a * F x y (a, p.2.1))).submatrix (Prod.map id eK) (Prod.map id eK)
    with hωdef
  have hVω := infoPotential_reindexK α hα eK _ hωc
  rw [← hωdef] at hVω
  have hωd : IsDensity ω := density_submatrix (Equiv.prodCongr (Equiv.refl X) eK) _ hωc
  -- tracing out the message gives back the state before Alice's isometry
  have htrC : traceC ω = Steps.cohTK μ F := by
    rw [hωdef, Steps.cohTK, traceC_reduce_submatrix]
    have h2 : (fun p : (X × (Y × (Y × B))) × (Fin (2 ^ q) × (X × W)) =>
        (fun p : (X × (Y × (Y × (Reg.of (B × Fin (2 ^ q)))))) × (X × W) =>
          if p.2.1 = p.1.1 ∧ p.1.2.2.1 = p.1.2.1 then
            (Real.sqrt (μ (p.1.1, p.1.2.1)) : ℂ) *
              (∑ a, U p.1.1 (p.2.2, p.1.2.2.2.2) a * F p.1.1 p.1.2.1 (a, p.1.2.2.2.1))
          else 0) ((p.1.1, eK (p.1.2, p.2.1)), p.2.2)) =
        (fun p : (X × (Y × (Y × B))) × (Fin (2 ^ q) × (X × W)) =>
          ∑ k : X × A, (Matrix.of fun (j : Fin (2 ^ q) × (X × W)) (k : X × A) =>
            if j.2.1 = k.1 then U k.1 (j.2.2, j.1) k.2 else 0) p.2 k *
          (fun p : (X × (Y × (Y × B))) × (X × A) =>
            if p.2.1 = p.1.1 ∧ p.1.2.2.1 = p.1.2.1 then
              (Real.sqrt (μ (p.1.1, p.1.2.1)) : ℂ) * F p.1.1 p.1.2.1 (p.2.2, p.1.2.2.2)
            else 0) (p.1, k)) := by
      funext ⟨⟨x, ⟨yR, ⟨y, b⟩⟩⟩, ⟨c, ⟨x', w⟩⟩⟩
      simp only [Matrix.of_apply, Fintype.sum_prod_type, eK, Equiv.coe_fn_mk]
      by_cases hx : x' = x
      · subst hx
        rw [Finset.sum_eq_single x' (by intro z _ hz; simp [Ne.symm hz]) (by simp)]
        by_cases hy : y = yR
        · simp only [hy, if_true, and_self, true_and]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          ring
        · simp [hy]
      · rw [if_neg (by tauto)]
        refine (Finset.sum_eq_zero (fun z _ => Finset.sum_eq_zero (fun a _ => ?_))).symm
        by_cases h1 : x' = z
        · subst h1; simp [hx]
        · simp [h1]
    rw [h2]
    exact reduce_isometry (fun p : (X × (Y × (Y × B))) × (X × A) =>
            if p.2.1 = p.1.1 ∧ p.1.2.2.1 = p.1.2.1 then
              (Real.sqrt (μ (p.1.1, p.1.2.1)) : ℂ) * F p.1.1 p.1.2.1 (p.2.2, p.1.2.2.2)
            else 0) _ (isometry_V q U hU)
  -- the state of the message term
  let eKB : (Y × (Y × B)) ≃ Y × B' := Equiv.prodCongr (Equiv.refl Y) eB.symm
  set τ := reduce (fun p : ((X × Y) × (B' × Fin (2 ^ q))) × (Reg.of (X × W)) =>
          gvec (A := W) (B := Reg.of (B × Fin (2 ^ q))) (A' := Reg.of (X × W))
            (B' := Reg.of (B' × Fin (2 ^ q))) μ (fun x y (p : W × (Reg.of (B × Fin (2 ^ q)))) =>
              ∑ a, U x (p.1, p.2.2) a * F x y (a, p.2.1))
            (Equiv.refl (Reg.of (X × W)))
            ((Equiv.prodCongr eB (Equiv.refl (Fin (2 ^ q)))).trans
              (Equiv.prodAssoc Y B (Fin (2 ^ q)))) (p.1.1, (p.2, p.1.2))) with hτdef
  have hτd : IsDensity τ := by
    rw [hτdef]
    apply reduce_density
    have h0 := gvec_unit (A := W) (B := Reg.of (B × Fin (2 ^ q))) (A' := Reg.of (X × W))
      (B' := Reg.of (B' × Fin (2 ^ q))) μ hμ _ hF'
      (Equiv.refl (Reg.of (X × W)))
      ((Equiv.prodCongr eB (Equiv.refl (Fin (2 ^ q)))).trans (Equiv.prodAssoc Y B (Fin (2 ^ q))))
    let e : ((X × Y) × (B' × Fin (2 ^ q))) × (Reg.of (X × W)) ≃
        (X × Y) × ((Reg.of (X × W)) × (Reg.of (B' × Fin (2 ^ q)))) :=
      { toFun := fun p => (p.1.1, (p.2, p.1.2))
        invFun := fun q => ((q.1, q.2.2), q.2.1)
        left_inv := fun p => rfl
        right_inv := fun q => rfl }
    exact unit_comp e _ h0
  have hωτ : ω = τ.submatrix
      (fun i : X × ((Y × (Y × B)) × Fin (2 ^ q)) => ((i.1, (eKB i.2.1).1), ((eKB i.2.1).2, i.2.2)))
      (fun i : X × ((Y × (Y × B)) × Fin (2 ^ q)) => ((i.1, (eKB i.2.1).1), ((eKB i.2.1).2, i.2.2))) := by
    rw [hωdef, hτdef]
    ext i i'
    simp only [Matrix.submatrix_apply, Steps.cohTK, reduce]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [gvec, eK, eKB, Equiv.coe_fn_mk, Prod.map, id, Equiv.trans_apply,
      Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.prodAssoc_apply, Equiv.apply_symm_apply]
  have hchain := chain_rule τ hτd eKB
  rw [← hωτ] at hchain
  have h35 := theorem_3_5 α hα ω hωd
  rw [htrC, hVω] at h35
  exact ⟨h35.1, le_trans h35.2 (by linarith)⟩

end



section
variable {X Y O : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

lemma bob_term_nonneg {A B : Reg} (W : Reg) (q : ℕ) (U : Y → Matrix (W × Fin (2 ^ q)) B ℂ)
    (hU : ∀ y, IsIsometry (U y)) (μ : X × Y → ℝ) (hμ : IsDist μ) (F : X → Y → A × B → ℂ)
    (hF : ∀ x y, IsUnitVec (F x y)) {A' : Reg} (eA : A' ≃ X × A) :
    0 ≤ condMutualInfo (T := X × Y) (K := A') (C := Fin (2 ^ q))
        (reduce (fun p : ((X × Y) × (A' × Fin (2 ^ q))) × (Reg.of (Y × W)) =>
          gvec (A := Reg.of (A × Fin (2 ^ q))) (B := W) (A' := Reg.of (A' × Fin (2 ^ q)))
            (B' := Reg.of (Y × W)) μ (fun x y (p : (Reg.of (A × Fin (2 ^ q))) × W) =>
              ∑ b, U y (p.2, p.1.2) b * F x y (p.1.1, b))
            ((Equiv.prodCongr eA (Equiv.refl (Fin (2 ^ q)))).trans
              (Equiv.prodAssoc X A (Fin (2 ^ q))))
            (Equiv.refl (Reg.of (Y × W))) (p.1.1, ((p.1.2.1, p.1.2.2), p.2)))) := by
  apply cmi_nonneg
  apply reduce_density
  have hF'' : ∀ x y, IsUnitVec ((fun x y (p : (Reg.of (A × Fin (2 ^ q))) × W) =>
      ∑ b, U y (p.2, p.1.2) b * F x y (p.1.1, b)) x y) :=
    fun x y => unit_bob q (U y) (hU y) (F x y) (hF x y)
  have h0 := gvec_unit (A := Reg.of (A × Fin (2 ^ q))) (B := W) (A' := Reg.of (A' × Fin (2 ^ q)))
    (B' := Reg.of (Y × W)) μ hμ _ hF''
    ((Equiv.prodCongr eA (Equiv.refl (Fin (2 ^ q)))).trans (Equiv.prodAssoc X A (Fin (2 ^ q))))
    (Equiv.refl (Reg.of (Y × W)))
  let e : ((X × Y) × (A' × Fin (2 ^ q))) × (Reg.of (Y × W)) ≃
      (X × Y) × ((Reg.of (A' × Fin (2 ^ q))) × (Reg.of (Y × W))) :=
    { toFun := fun p => (p.1.1, ((p.1.2.1, p.1.2.2), p.2))
      invFun := fun q => ((q.1, q.2.1), q.2.2)
      left_inv := fun p => rfl
      right_inv := fun q => rfl }
  exact unit_comp e _ h0

theorem main_ind [Fintype O] (α : Matrix X X ℂ) (hα : IsPosDefDensity α) (μ : X × Y → ℝ)
    (hμ : IsDist μ) :
    ∀ {A B : Reg} (s : Steps X Y O A B), s.IsValid → ∀ (F : X → Y → A × B → ℂ),
      (∀ x y, IsUnitVec (F x y)) → ∀ (A' B' : Reg) (eA : A' ≃ X × A) (eB : B' ≃ Y × B),
        0 ≤ aliceInc α μ s F ∧
          aliceInc α μ s F ≤ 9 / 2 * ((s.toPure A' B' eA eB).qicTerms (R := X × Y)
            (gvec μ F eA eB)).sum := by
  intro A B s
  induction s with
  | done E =>
    intro _ F _ A' B' eA eB
    rw [aliceInc_done]
    simp [Steps.toPure, Steps.qicTerms]
  | alice W q U rest ih =>
    intro hv F hF A' B' eA eB
    obtain ⟨hU, hrest⟩ := hv
    rw [aliceInc_alice, alice_qic, List.sum_cons]
    have hcore := alice_core W q U hU α hα μ hμ F hF eB
    have ihr := ih hrest _ (fun x y => unit_alice q (U x) (hU x) (F x y) (hF x y))
      (Reg.of (X × W)) (Reg.of (B' × Fin (2 ^ q))) (Equiv.refl _)
      ((Equiv.prodCongr eB (Equiv.refl (Fin (2 ^ q)))).trans (Equiv.prodAssoc _ _ _))
    constructor
    · linarith [hcore.1, ihr.1]
    · linarith [hcore.2, ihr.2]
  | bob W q U rest ih =>
    intro hv F hF A' B' eA eB
    obtain ⟨hU, hrest⟩ := hv
    rw [aliceInc_bob, bob_qic, List.sum_cons]
    have hb := bob_term_nonneg W q U hU μ hμ F hF eA
    have ihr := ih hrest _ (fun x y => unit_bob q (U y) (hU y) (F x y) (hF x y))
      (Reg.of (A' × Fin (2 ^ q))) (Reg.of (Y × W))
      ((Equiv.prodCongr eA (Equiv.refl (Fin (2 ^ q)))).trans (Equiv.prodAssoc _ _ _))
      (Equiv.refl _)
    constructor
    · exact ihr.1
    · linarith [ihr.2]

end

theorem cor37 : ∃ C1 : ℝ, 0 < C1 ∧
    ∀ (X Y O : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype O]
      (P : SafeProtocol X Y O), P.IsValid →
      ∀ μ : X × Y → ℝ, IsDist μ → ∀ α : Matrix X X ℂ, IsPosDefDensity α →
        0 ≤ P.aliceIncrementSum α μ ∧ P.aliceIncrementSum α μ ≤ C1 * P.QIC μ := by
  refine ⟨9, by norm_num, ?_⟩
  intro X Y O _ _ _ _ _ P hP μ hμ α hα
  have h := main_ind α hα μ hμ P.steps hP.2 (fun _ _ => P.θ) (fun _ _ => hP.1)
    (Reg.of (X × P.A0)) (Reg.of (Y × P.B0)) (Equiv.refl _) (Equiv.refl _)
  have e1 : P.aliceIncrementSum α μ = aliceInc α μ P.steps (fun _ _ => P.θ) := rfl
  have e2 : P.QIC μ = 1 / 2 * ((P.steps.toPure (Reg.of (X × P.A0)) (Reg.of (Y × P.B0))
      (Equiv.refl _) (Equiv.refl _)).qicTerms (R := X × Y)
        (gvec μ (fun _ _ => P.θ) (Equiv.refl (Reg.of (X × P.A0)))
          (Equiv.refl (Reg.of (Y × P.B0))))).sum := by
    show 1 / 2 * (P.toPure.steps.qicTerms (P.toPure.cohInit μ)).sum = _
    rw [cohInit_eq]
    rfl
  rw [e1, e2]
  constructor
  · exact h.1
  · linarith [h.2]

end C37
end InfoPotentialQIC

open InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Corollary 3.7, p. 13. -/
theorem solution :
    ∃ C1 : ℝ, 0 < C1 ∧
      ∀ (X Y O : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype O]
        (P : SafeProtocol X Y O), P.IsValid →
        ∀ μ : X × Y → ℝ, IsDist μ → ∀ α : Matrix X X ℂ, IsPosDefDensity α →
          0 ≤ P.aliceIncrementSum α μ ∧ P.aliceIncrementSum α μ ≤ C1 * P.QIC μ :=
  InfoPotentialQIC.C37.cor37
