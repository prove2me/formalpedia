-- Prove2me | solution 1 for NoLowDegTest.theorem_3_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:53:46.928137+00:00
-- url     : https://prove2.me/submissions/c7be4c1e-ec5e-4ecf-9c08-67175e4936a7

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_66.hex_1e.Def_NoLowDegTest_Haar
import Theorems.hex_a4.hex_88.Thm_NoLowDegTest_fact_2_7
import Theorems.hex_8d.hex_9c.Thm_NoLowDegTest_lemma_2_9

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix ComplexOrder MeasureTheory

open NoLowDegTest

namespace TNTool

open Polynomial

/-- Sum of the absolute real parts of the roots of a complex polynomial. -/
noncomputable def tnr (p : ℂ[X]) : ℝ := (p.roots.map (fun z => |z.re|)).sum

lemma tnr_mul {p r : ℂ[X]} (hp : p ≠ 0) (hr : r ≠ 0) : tnr (p * r) = tnr p + tnr r := by
  unfold tnr
  rw [Polynomial.roots_mul (mul_ne_zero hp hr), Multiset.map_add, Multiset.sum_add]

lemma tnr_X_pow (n : ℕ) : tnr ((X : ℂ[X]) ^ n) = 0 := by
  unfold tnr
  rw [Polynomial.roots_X_pow, Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_nsmul,
    Multiset.sum_singleton, Complex.zero_re, abs_zero, smul_zero]

lemma traceNorm_eq_sum_abs {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ)
    (hA : A.IsHermitian) : traceNorm A = ∑ i, |hA.eigenvalues i| := by
  unfold traceNorm
  have hB := isHermitian_conjTranspose_mul_self A
  have h1 : Aᴴ * A = cfc (fun x : ℝ => x ^ 2) A := by
    rw [cfc_pow_id A 2 hA.isSelfAdjoint, sq, hA.eq]
  have h2 : (Aᴴ * A).charpoly.roots =
      Multiset.map (fun i => ((hA.eigenvalues i ^ 2 : ℝ) : ℂ)) Finset.univ.val := by
    rw [h1, hA.charpoly_cfc_eq, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C]
      rw [Multiset.bind_singleton]
      rfl
    · rw [Finset.prod_ne_zero_iff]
      exact fun i _ => Polynomial.X_sub_C_ne_zero _
  rw [hB.roots_charpoly_eq_eigenvalues] at h2
  have h4 := congrArg (fun s => (s.map (fun z : ℂ => Real.sqrt (RCLike.re z))).sum) h2
  simp only [Multiset.map_map, Function.comp_def, RCLike.re_to_complex,
    Complex.ofReal_re] at h4
  simp only [Finset.sum_eq_multiset_sum]
  refine h4.trans ?_
  congr 1
  apply Multiset.map_congr rfl
  intro i _
  exact Real.sqrt_sq_eq_abs _

lemma traceNorm_eq_tnr {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ)
    (hA : A.IsHermitian) : traceNorm A = tnr A.charpoly := by
  rw [traceNorm_eq_sum_abs A hA, tnr, hA.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.map_map, Function.comp_def]
  rw [Finset.sum_eq_multiset_sum]
  congr 1

lemma traceNorm_reindex {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    (e : κ ≃ κ') (A : Matrix κ κ ℂ) (hA : A.IsHermitian) :
    traceNorm (Matrix.reindex e e A) = traceNorm A := by
  have hA' : (Matrix.reindex e e A).IsHermitian := by
    simp only [Matrix.reindex_apply]
    exact hA.submatrix _
  rw [traceNorm_eq_tnr _ hA', traceNorm_eq_tnr _ hA, Matrix.charpoly_reindex]

/-- Trace norm of a block-diagonal Hermitian matrix with respect to a predicate. -/
lemma traceNorm_two_block {X : Type*} [Fintype X] [DecidableEq X] (A : Matrix X X ℂ)
    (hA : A.IsHermitian) (P : X → Prop) [DecidablePred P]
    (hblk : ∀ x y, P x → ¬ P y → A x y = 0) :
    traceNorm A = traceNorm (A.submatrix (Subtype.val : {x // P x} → X) Subtype.val) +
      traceNorm (A.submatrix (Subtype.val : {x // ¬ P x} → X) Subtype.val) := by
  set e : {x // P x} ⊕ {x // ¬ P x} ≃ X := Equiv.sumCompl P
  have h1 : traceNorm A = traceNorm (Matrix.reindex e.symm e.symm A) :=
    (traceNorm_reindex e.symm A hA).symm
  have hblk2 : ∀ x y, ¬ P x → P y → A x y = 0 := by
    intro x y hx hy
    have := hblk y x hy hx
    have h := congrFun (congrFun hA.eq x) y
    rw [Matrix.conjTranspose_apply, this, star_zero] at h
    exact h.symm
  have h2 : Matrix.reindex e.symm e.symm A = Matrix.fromBlocks
      (A.submatrix (Subtype.val : {x // P x} → X) Subtype.val) 0
      (A.submatrix (Subtype.val : {x // ¬ P x} → X) (Subtype.val : {x // P x} → X))
      (A.submatrix (Subtype.val : {x // ¬ P x} → X) Subtype.val) := by
    ext i j
    rcases i with a | a <;> rcases j with b | b
    · simp [e, Matrix.reindex_apply]
    · simp only [e, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply]
      exact hblk _ _ a.2 b.2
    · simp [e, Matrix.reindex_apply]
    · simp [e, Matrix.reindex_apply]
  have hA1 : (A.submatrix (Subtype.val : {x // P x} → X) Subtype.val).IsHermitian := hA.submatrix _
  have hA2 : (A.submatrix (Subtype.val : {x // ¬ P x} → X) Subtype.val).IsHermitian :=
    hA.submatrix _
  have hA' : (Matrix.reindex e.symm e.symm A).IsHermitian := by
    simp only [Matrix.reindex_apply]
    exact hA.submatrix _
  rw [h1, traceNorm_eq_tnr _ hA', traceNorm_eq_tnr _ hA1, traceNorm_eq_tnr _ hA2, h2,
    Matrix.charpoly_fromBlocks_zero₁₂]
  exact tnr_mul (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero

/-- Isometric conjugation preserves the trace norm of a Hermitian matrix. -/
lemma traceNorm_conj_isometry {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (W : Matrix Y X ℂ) (hW : Wᴴ * W = 1) (B : Matrix X X ℂ)
    (hB : B.IsHermitian) : traceNorm (W * B * Wᴴ) = traceNorm B := by
  have hH : (W * B * Wᴴ).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hB.eq, Matrix.mul_assoc]
  rw [traceNorm_eq_tnr _ hH, traceNorm_eq_tnr _ hB]
  have h := Matrix.charpoly_mul_comm' W (B * Wᴴ)
  rw [Matrix.mul_assoc B, hW, Matrix.mul_one, ← Matrix.mul_assoc] at h
  have h' := congrArg tnr h
  rw [tnr_mul (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero,
    tnr_mul (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero,
    tnr_X_pow, tnr_X_pow] at h'
  linarith

/-- The inclusion isometry of a subtype. -/
def incl {X : Type*} [DecidableEq X] (P : X → Prop) : Matrix X {x // P x} ℂ :=
  fun x y => if x = y.1 then 1 else 0

lemma incl_isometry {X : Type*} [Fintype X] [DecidableEq X] (P : X → Prop) [DecidablePred P] :
    (incl P)ᴴ * incl P = 1 := by
  ext a b
  simp only [incl, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single a.1]
  · by_cases h : a = b
    · subst h; simp
    · have : ¬ a.1 = b.1 := fun h' => h (Subtype.ext h')
      simp [this, h]
  · intro x _ hx
    have : ¬ x = a.1 := hx
    simp [this]
  · simp

lemma incl_mul_apply {X Z : Type*} [Fintype X] [DecidableEq X] (P : X → Prop) [DecidablePred P]
    (M : Matrix {x // P x} Z ℂ) (x : X) (b : Z) :
    (incl P * M) x b = if hx : P x then M ⟨x, hx⟩ b else 0 := by
  rw [Matrix.mul_apply]
  by_cases hx : P x
  · rw [dif_pos hx, Finset.sum_eq_single ⟨x, hx⟩]
    · simp [incl]
    · intro c _ hc
      have : ¬ x = c.1 := fun h' => hc (Subtype.ext h'.symm)
      simp [incl, this]
    · simp
  · rw [dif_neg hx]
    apply Finset.sum_eq_zero
    intro c _
    have : ¬ x = c.1 := fun h' => hx (h' ▸ c.2)
    simp [incl, this]

lemma mul_incl_conj_apply {X Z : Type*} [Fintype X] [DecidableEq X] (P : X → Prop)
    [DecidablePred P] (N : Matrix Z {x // P x} ℂ) (a : Z) (y : X) :
    (N * (incl P)ᴴ) a y = if hy : P y then N a ⟨y, hy⟩ else 0 := by
  rw [Matrix.mul_apply]
  by_cases hy : P y
  · rw [dif_pos hy, Finset.sum_eq_single ⟨y, hy⟩]
    · simp [incl]
    · intro c _ hc
      have : ¬ y = c.1 := fun h' => hc (Subtype.ext h'.symm)
      simp [incl, this]
    · simp
  · rw [dif_neg hy]
    apply Finset.sum_eq_zero
    intro c _
    have : ¬ y = c.1 := fun h' => hy (h' ▸ c.2)
    simp [incl, this]

/-- Compressing by a diagonal projection: trace norm of the compression equals that of the
submatrix. -/
lemma traceNorm_compress {X : Type*} [Fintype X] [DecidableEq X] (D : Matrix X X ℂ)
    (hD : D.IsHermitian) (P : X → Prop) [DecidablePred P] :
    traceNorm (Matrix.diagonal (fun x => if P x then (1 : ℂ) else 0) * D *
        Matrix.diagonal (fun x => if P x then (1 : ℂ) else 0)) =
      traceNorm (D.submatrix (Subtype.val : {x // P x} → X) Subtype.val) := by
  have key := traceNorm_conj_isometry (incl P) (incl_isometry P)
    (D.submatrix (Subtype.val : {x // P x} → X) Subtype.val) (hD.submatrix _)
  rw [← key]
  congr 1
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_incl_conj_apply]
  by_cases hy : P y
  · rw [dif_pos hy, incl_mul_apply]
    by_cases hx : P x
    · simp [hx, hy]
    · simp [hx]
  · simp [hy]

lemma proj_herm {κ : Type*} [Fintype κ] (v : κ → ℂ) : (proj v)ᴴ = proj v := by
  unfold proj
  rw [Matrix.conjTranspose_vecMulVec, star_star]

end TNTool

namespace L39

open TNTool

/-- The variational bound `tr(MD) ≤ ‖D‖₁/2` for `0 ≤ M ≤ 1` and traceless Hermitian `D`. -/
lemma trace_mul_le_half {κ : Type*} [Fintype κ] [DecidableEq κ] (M D : Matrix κ κ ℂ)
    (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) (hD : D.IsHermitian) (htr : D.trace = 0) :
    (Matrix.trace (M * D)).re ≤ traceNorm D / 2 := by
  set U : Matrix κ κ ℂ := (hD.eigenvectorUnitary : Matrix κ κ ℂ) with hU
  have hUU' : star U * U = 1 := Unitary.star_mul_self_of_mem (hD.eigenvectorUnitary).2
  have hDdiag : D = U * Matrix.diagonal (RCLike.ofReal ∘ hD.eigenvalues) * star U := by
    have := hD.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  set N := star U * M * U with hN
  have hNpsd : N.PosSemidef := by
    have := hM.conjTranspose_mul_mul_same U
    show (star U * M * U).PosSemidef
    rw [Matrix.star_eq_conjTranspose]
    exact this
  have hN1 : (1 - N).PosSemidef := by
    have := hM1.conjTranspose_mul_mul_same U
    rw [← Matrix.star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU'] at this
    show (1 - star U * M * U).PosSemidef
    exact this
  have htrMD : (M * D).trace = ∑ i, N i i * (hD.eigenvalues i : ℂ) := by
    conv_lhs => rw [hDdiag]
    have : M * (U * Matrix.diagonal (RCLike.ofReal ∘ hD.eigenvalues) * star U) =
        (M * U * Matrix.diagonal (RCLike.ofReal ∘ hD.eigenvalues)) * star U := by
      simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    unfold Matrix.trace
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.diag_apply, Matrix.mul_diagonal]
    rfl
  have hμ0 : ∀ i, 0 ≤ (N i i).re ∧ (N i i).im = 0 := by
    intro i
    have := hNpsd.diag_nonneg (i := i)
    exact ⟨(Complex.nonneg_iff.mp this).1, ((Complex.nonneg_iff.mp this).2).symm⟩
  have hμ1 : ∀ i, (N i i).re ≤ 1 := by
    intro i
    have := hN1.diag_nonneg (i := i)
    rw [Matrix.sub_apply, Matrix.one_apply_eq] at this
    have h := (Complex.nonneg_iff.mp this).1
    simp at h
    linarith
  have hsumL : ∑ i, hD.eigenvalues i = 0 := by
    have := hD.trace_eq_sum_eigenvalues
    rw [htr] at this
    have h2 := congrArg Complex.re this
    simpa using h2.symm
  rw [htrMD, Complex.re_sum, traceNorm_eq_sum_abs D hD]
  have key : ∀ i, (N i i * (hD.eigenvalues i : ℂ)).re ≤ (|hD.eigenvalues i| + hD.eigenvalues i) / 2 := by
    intro i
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    obtain ⟨h0, _⟩ := hμ0 i
    have h1 := hμ1 i
    rcases le_or_gt 0 (hD.eigenvalues i) with hl | hl
    · rw [abs_of_nonneg hl]
      nlinarith
    · rw [abs_of_neg hl]
      nlinarith
  calc ∑ i, (N i i * (hD.eigenvalues i : ℂ)).re ≤ ∑ i, (|hD.eigenvalues i| + hD.eigenvalues i) / 2 :=
        Finset.sum_le_sum (fun i _ => key i)
    _ = (∑ i, |hD.eigenvalues i|) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, hsumL, add_zero]

lemma trace_mul_proj {κ : Type*} [Fintype κ] (M : Matrix κ κ ℂ) (w : κ → ℂ) :
    Matrix.trace (M * proj w) = star w ⬝ᵥ (M *ᵥ w) := by
  unfold Matrix.trace proj
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma norm_omegaPow (q : ℕ) (a : ZMod q) : ‖omegaPow q a‖ = 1 := by
  unfold omegaPow
  rw [Complex.norm_exp]
  have : (2 * ↑Real.pi * Complex.I * ((a.val : ℂ) / (q : ℂ))).re = 0 := by
    simp [Complex.mul_re, Complex.div_re]
  rw [this, Real.exp_zero]

lemma tensorPow_trace {κ : Type*} [Fintype κ] (ψ : κ → ℂ) (hψ : IsUnitVec ψ) (k : ℕ) :
    Matrix.trace (proj (tensorPow ψ k)) = 1 := by
  unfold Matrix.trace proj tensorPow
  simp only [Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_prod]
  have e : ∀ a : Fin k → κ, (∏ j, ψ (a j)) * ∏ j, star (ψ (a j)) =
      ∏ j, ((‖ψ (a j)‖ ^ 2 : ℝ) : ℂ) := by
    intro a
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    have hs : star (ψ (a j)) = (starRingEnd ℂ) (ψ (a j)) := rfl
    rw [hs, Complex.mul_conj', Complex.ofReal_pow]
  simp only [e]
  have h2 := Finset.sum_pow' (Finset.univ : Finset κ) (fun x => ((‖ψ x‖ ^ 2 : ℝ) : ℂ)) k
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  unfold IsUnitVec at hψ
  rw [← Complex.ofReal_sum, hψ]
  simp

lemma tensorPow_unit {κ : Type*} [Fintype κ] (ψ : κ → ℂ) (hψ : IsUnitVec ψ) (k : ℕ) :
    IsUnitVec (tensorPow ψ k) := by
  unfold IsUnitVec tensorPow
  simp only [norm_prod, ← Finset.prod_pow]
  have h2 := Finset.sum_pow' (Finset.univ : Finset κ) (fun x => ‖ψ x‖ ^ 2) k
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  unfold IsUnitVec at hψ
  rw [hψ, one_pow]

/-- The embedding `E_r : |a'⟩ ↦ |a' r⟩` of `k` copies into `k + s` copies with tail `r`. -/
noncomputable def Emb {ι : Type*} [DecidableEq ι] (k s : ℕ) (r : Fin s → ι) :
    Matrix (Fin (k + s) → ι) (Fin k → ι) ℂ :=
  fun a a' => if (fun i => a (Fin.castAdd s i)) = a' ∧ (fun i => a (Fin.natAdd k i)) = r then 1 else 0

lemma head_tail_iff {ι : Type*} (k s : ℕ) (a : Fin (k + s) → ι) (a' : Fin k → ι) (r : Fin s → ι) :
    ((fun i => a (Fin.castAdd s i)) = a' ∧ (fun i => a (Fin.natAdd k i)) = r) ↔
      a = Fin.append a' r := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [← h1, ← h2]
    exact (Fin.append_castAdd_natAdd).symm
  · rintro rfl
    constructor
    · funext i; exact Fin.append_left a' r i
    · funext i; exact Fin.append_right a' r i

lemma Emb_apply {ι : Type*} [DecidableEq ι] (k s : ℕ) (r : Fin s → ι) (a : Fin (k + s) → ι)
    (a' : Fin k → ι) : Emb k s r a a' = if a = Fin.append a' r then 1 else 0 := by
  unfold Emb
  by_cases h : a = Fin.append a' r
  · rw [if_pos ((head_tail_iff k s a a' r).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((head_tail_iff k s a a' r).mp h')), if_neg h]

lemma Emb_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (k s : ℕ) :
    ∑ r : Fin s → ι, Emb k s r * (Emb k s r)ᴴ = 1 := by
  ext a b
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have e : ∀ r : Fin s → ι, ∑ a' : Fin k → ι, Emb k s r a a' * star (Emb k s r b a') =
      if (fun i => a (Fin.natAdd k i)) = r ∧ a = b then 1 else 0 := by
    intro r
    simp only [Emb_apply]
    rw [Finset.sum_eq_single (fun i => a (Fin.castAdd s i))]
    · by_cases h1 : (fun i => a (Fin.natAdd k i)) = r
      · have ha : a = Fin.append (fun i => a (Fin.castAdd s i)) r := by
          rw [← h1]; exact (Fin.append_castAdd_natAdd).symm
        rw [if_pos ha]
        by_cases hab : a = b
        · have hb : b = Fin.append (fun i => a (Fin.castAdd s i)) r := hab ▸ ha
          rw [if_pos hb, if_pos (show (fun i => a (Fin.natAdd k i)) = r ∧ a = b from ⟨h1, hab⟩)]
          simp
        · have hb : ¬ b = Fin.append (fun i => a (Fin.castAdd s i)) r :=
            fun h => hab (ha.trans h.symm)
          have hc : ¬ ((fun i => a (Fin.natAdd k i)) = r ∧ a = b) := fun h => hab h.2
          rw [if_neg hb, if_neg hc]
          simp
      · have ha : ¬ a = Fin.append (fun i => a (Fin.castAdd s i)) r := by
          intro h
          apply h1
          funext i
          rw [h]
          exact Fin.append_right _ r i
        have hc : ¬ ((fun i => a (Fin.natAdd k i)) = r ∧ a = b) := fun h => h1 h.1
        rw [if_neg ha, if_neg hc]
        simp
    · intro a' _ ha'
      have ha : ¬ a = Fin.append a' r := by
        intro h
        apply ha'
        funext i
        rw [h]
        exact (Fin.append_left a' r i).symm
      rw [if_neg ha]
      simp
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [e]
  rw [Finset.sum_eq_single (fun i => a (Fin.natAdd k i))]
  · by_cases hab : a = b
    · rw [if_pos (show (fun i => a (Fin.natAdd k i)) = (fun i => a (Fin.natAdd k i)) ∧ a = b
        from ⟨rfl, hab⟩), if_pos hab]
    · have hc : ¬ ((fun i => a (Fin.natAdd k i)) = (fun i => a (Fin.natAdd k i)) ∧ a = b) :=
        fun h => hab h.2
      rw [if_neg hc, if_neg hab]
  · intro r _ hr
    have hc : ¬ ((fun i => a (Fin.natAdd k i)) = r ∧ a = b) := fun h => hr h.1.symm
    rw [if_neg hc]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `M ⊗ I` on `k + s` copies. -/
noncomputable def Mext {ι : Type*} [Fintype ι] [DecidableEq ι] (k s : ℕ)
    (M : Matrix (Fin k → ι) (Fin k → ι) ℂ) : Matrix (Fin (k + s) → ι) (Fin (k + s) → ι) ℂ :=
  ∑ r : Fin s → ι, Emb k s r * M * (Emb k s r)ᴴ

lemma Mext_psd {ι : Type*} [Fintype ι] [DecidableEq ι] (k s : ℕ)
    (M : Matrix (Fin k → ι) (Fin k → ι) ℂ) (hM : M.PosSemidef) : (Mext k s M).PosSemidef := by
  unfold Mext
  apply Matrix.posSemidef_sum
  intro r _
  exact hM.mul_mul_conjTranspose_same _

lemma one_sub_Mext_psd {ι : Type*} [Fintype ι] [DecidableEq ι] (k s : ℕ)
    (M : Matrix (Fin k → ι) (Fin k → ι) ℂ) (hM : (1 - M).PosSemidef) :
    (1 - Mext k s M).PosSemidef := by
  have : 1 - Mext k s M = ∑ r : Fin s → ι, Emb k s r * (1 - M) * (Emb k s r)ᴴ := by
    unfold Mext
    rw [← Emb_sum k s, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [this]
  apply Matrix.posSemidef_sum
  intro r _
  exact hM.mul_mul_conjTranspose_same _

lemma Emb_tensor {ι : Type*} [Fintype ι] [DecidableEq ι] (k s : ℕ) (r : Fin s → ι) (ψ : ι → ℂ) :
    (Emb k s r)ᴴ *ᵥ tensorPow ψ (k + s) = tensorPow ψ s r • tensorPow ψ k := by
  funext a'
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.conjTranspose_apply, Emb_apply]
  rw [Finset.sum_eq_single (Fin.append a' r)]
  · rw [if_pos rfl, star_one, one_mul]
    unfold tensorPow
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    ring
  · intro a _ ha
    rw [if_neg ha, star_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Mext_form {ι : Type*} [Fintype ι] [DecidableEq ι] (k s : ℕ)
    (M : Matrix (Fin k → ι) (Fin k → ι) ℂ) (ψ : ι → ℂ) (hψ : IsUnitVec ψ) :
    star (tensorPow ψ (k + s)) ⬝ᵥ (Mext k s M *ᵥ tensorPow ψ (k + s)) =
      star (tensorPow ψ k) ⬝ᵥ (M *ᵥ tensorPow ψ k) := by
  unfold Mext
  rw [Matrix.sum_mulVec, dotProduct_sum]
  have e : ∀ r : Fin s → ι, star (tensorPow ψ (k + s)) ⬝ᵥ
      ((Emb k s r * M * (Emb k s r)ᴴ) *ᵥ tensorPow ψ (k + s)) =
      ((‖tensorPow ψ s r‖ ^ 2 : ℝ) : ℂ) * (star (tensorPow ψ k) ⬝ᵥ (M *ᵥ tensorPow ψ k)) := by
    intro r
    have hv : star (tensorPow ψ (k + s)) ᵥ* Emb k s r =
        star ((Emb k s r)ᴴ *ᵥ tensorPow ψ (k + s)) := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Emb_tensor, Matrix.dotProduct_mulVec,
      hv, Emb_tensor, Matrix.mulVec_smul, star_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    congr 1
    rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_comm]
    rfl
  simp only [e]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  have hu := tensorPow_unit ψ hψ s
  unfold IsUnitVec at hu
  rw [hu, Complex.ofReal_one, one_mul]

open QAdvFew.PoQOracle.Supplement in
/-- The column map `U ↦ U|i₀⟩`. -/
noncomputable def col {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U : Matrix.unitaryGroup ι ℂ) : ι → ℂ :=
  fun i => (U : Matrix ι ι ℂ) i (Classical.choice (inferInstance : Nonempty ι))

open QAdvFew.PoQOracle.Supplement in
lemma haarState_eq {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    haarState ι = (haarU ι).map col := by
  unfold haarState
  rw [dif_pos (show Nonempty ι from inferInstance)]
  rfl

lemma col_continuous {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Continuous (col : Matrix.unitaryGroup ι ℂ → ι → ℂ) := by
  unfold col
  apply continuous_pi
  intro i
  exact (continuous_apply _).comp ((continuous_apply i).comp continuous_subtype_val)

lemma col_unit {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U : Matrix.unitaryGroup ι ℂ) : IsUnitVec (col U) := by
  have h := U.2
  rw [Matrix.mem_unitaryGroup_iff'] at h
  set i0 := Classical.choice (inferInstance : Nonempty ι)
  have h2 := congrFun (congrFun h i0) i0
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
  unfold IsUnitVec col
  have e : ∀ j, (star (U : Matrix ι ι ℂ)) i0 j * (U : Matrix ι ι ℂ) j i0 =
      ((‖(U : Matrix ι ι ℂ) j i0‖ ^ 2 : ℝ) : ℂ) := by
    intro j
    rw [Matrix.star_apply, Complex.ofReal_pow, ← Complex.conj_mul']
    rfl
  simp only [e] at h2
  rw [← Complex.ofReal_sum] at h2
  exact_mod_cast h2

open QAdvFew.PoQOracle.Supplement in
lemma integrable_cont {ι : Type} [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] (f : Matrix.unitaryGroup ι ℂ → E) (hf : Continuous f) :
    Integrable f (haarU ι) := by
  obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC _ ⟨x, rfl⟩)

lemma cont_tensor {ι : Type} [Fintype ι] (t : ℕ) (a : Fin t → ι) :
    Continuous (fun ψ : ι → ℂ => tensorPow ψ t a) := by
  unfold tensorPow
  exact continuous_finsetProd _ (fun j _ => continuous_apply _)

lemma cont_proj {ι : Type} [Fintype ι] (t : ℕ) (a b : Fin t → ι) :
    Continuous (fun ψ : ι → ℂ => proj (tensorPow ψ t) a b) := by
  unfold proj
  simp only [Matrix.vecMulVec_apply, Pi.star_apply]
  exact (cont_tensor t a).mul (continuous_star.comp (cont_tensor t b))

open QAdvFew.PoQOracle.Supplement in
lemma integral_haarState {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (f : (ι → ℂ) → ℂ) (hf : Continuous f) :
    ∫ ψ, f ψ ∂(haarState ι) = ∫ U, f (col U) ∂(haarU ι) := by
  rw [haarState_eq, integral_map col_continuous.aemeasurable hf.aestronglyMeasurable]

open QAdvFew.PoQOracle.Supplement in
lemma rhoHaar_entry {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (t : ℕ) (a b : Fin t → ι) :
    rhoHaar ι t a b = ∫ U, proj (tensorPow (col U) t) a b ∂(haarU ι) := by
  unfold rhoHaar
  exact integral_haarState _ (cont_proj t a b)

open QAdvFew.PoQOracle.Supplement in
lemma trace_M_rhoHaar {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (t : ℕ)
    (M : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    (M * rhoHaar ι t).trace =
      ∫ U, star (tensorPow (col U) t) ⬝ᵥ (M *ᵥ tensorPow (col U) t) ∂(haarU ι) := by
  have hint : ∀ a b : Fin t → ι, Integrable (fun U => M a b * proj (tensorPow (col U) t) b a)
      (haarU ι) := fun a b =>
    integrable_cont _ (continuous_const.mul ((cont_proj t b a).comp col_continuous))
  have e : ∀ U : Matrix.unitaryGroup ι ℂ, star (tensorPow (col U) t) ⬝ᵥ (M *ᵥ tensorPow (col U) t) =
      ∑ a, ∑ b, M a b * proj (tensorPow (col U) t) b a := by
    intro U
    rw [← trace_mul_proj]
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply]
  simp only [e]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hint a b))]
  unfold Matrix.trace
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Matrix.diag_apply, Matrix.mul_apply, integral_finsetSum _ (fun b _ => hint a b)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [rhoHaar_entry, ← integral_const_mul]

open QAdvFew.PoQOracle.Supplement in
lemma trace_rhoHaar {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (t : ℕ) :
    (rhoHaar ι t).trace = 1 := by
  have h := trace_M_rhoHaar (ι := ι) t (1 : Matrix (Fin t → ι) (Fin t → ι) ℂ)
  rw [Matrix.one_mul] at h
  rw [h]
  have e : ∀ U : Matrix.unitaryGroup ι ℂ, star (tensorPow (col U) t) ⬝ᵥ (1 *ᵥ tensorPow (col U) t) = 1 := by
    intro U
    rw [← trace_mul_proj, Matrix.one_mul, tensorPow_trace _ (col_unit U)]
  simp only [e]
  rw [integral_const]
  simp

open QAdvFew.PoQOracle.Supplement in
lemma rhoHaar_herm {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (t : ℕ) :
    (rhoHaar ι t).IsHermitian := by
  ext a b
  rw [Matrix.conjTranspose_apply, rhoHaar_entry, rhoHaar_entry, Complex.star_def, ← integral_conj]
  congr 1
  funext U
  unfold proj
  simp only [Matrix.vecMulVec_apply, Pi.star_apply]
  rw [map_mul, Complex.star_def, Complex.conj_conj, mul_comm]

lemma braket_norm_comm {κ : Type*} [Fintype κ] (φ ψ : κ → ℂ) :
    ‖braket φ ψ‖ = ‖braket ψ φ‖ := by
  unfold braket
  rw [Matrix.star_dotProduct, norm_star]

lemma cont_braket {κ : Type*} [Fintype κ] (φ : κ → ℂ) :
    Continuous (fun ψ : κ → ℂ => ‖braket ψ φ‖ ^ 2) := by
  unfold braket dotProduct
  apply Continuous.pow
  apply Continuous.norm
  exact continuous_finsetSum _ (fun i _ =>
    (continuous_star.comp (continuous_apply i)).mul continuous_const)

lemma near_measurable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (ε : ℝ) :
    MeasurableSet {ψ : ι → ℂ | ∃ φ ∈ PC C, 1 - ε ≤ ‖braket ψ φ‖ ^ 2} := by
  have e : {ψ : ι → ℂ | ∃ φ ∈ PC C, 1 - ε ≤ ‖braket ψ φ‖ ^ 2} =
      ⋃ c : C, {ψ : ι → ℂ | 1 - ε ≤ ‖braket ψ (phaseState (c : ι → ZMod q))‖ ^ 2} := by
    ext ψ
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, PC]
    constructor
    · rintro ⟨φ, ⟨c, hc, rfl⟩, h⟩
      exact ⟨⟨c, hc⟩, h⟩
    · rintro ⟨c, h⟩
      exact ⟨_, ⟨c.1, c.2, rfl⟩, h⟩
  rw [e]
  exact MeasurableSet.iUnion (fun c => measurableSet_le measurable_const
    (cont_braket _).measurable)

lemma form_le_one {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℂ) (hM1 : (1 - M).PosSemidef)
    (v : κ → ℂ) (hv : IsUnitVec v) : (star v ⬝ᵥ (M *ᵥ v)).re ≤ 1 := by
  have h := hM1.dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at h
  have h2 : (star v ⬝ᵥ v) = ((1 : ℝ) : ℂ) := by
    unfold IsUnitVec at hv
    rw [← hv, Complex.ofReal_sum]
    unfold dotProduct
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Pi.star_apply, Complex.ofReal_pow, mul_comm, ← Complex.mul_conj']
    rfl
  have h3 := (Complex.nonneg_iff.mp h).1
  rw [Complex.sub_re, h2, Complex.ofReal_re] at h3
  linarith

open QAdvFew.PoQOracle.Supplement in
lemma haar_accept_le {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (ε : ℝ) (k : ℕ)
    (M : Matrix (Fin k → ι) (Fin k → ι) ℂ) (hM : IsTester (PC C) ε k M) :
    (∫ U, star (tensorPow (col U) k) ⬝ᵥ (M *ᵥ tensorPow (col U) k) ∂(haarU ι)).re ≤
      1 / 3 + 2 / 3 * eta ι ε (PC C) := by
  obtain ⟨-, hM1, -, hrej⟩ := hM
  set N := {ψ : ι → ℂ | ∃ φ ∈ PC C, 1 - ε ≤ ‖braket ψ φ‖ ^ 2} with hN
  have hNm : MeasurableSet N := near_measurable C ε
  have hpre : MeasurableSet (col ⁻¹' N : Set (Matrix.unitaryGroup ι ℂ)) :=
    col_continuous.measurable hNm
  have hF : Continuous (fun U : Matrix.unitaryGroup ι ℂ =>
      star (tensorPow (col U) k) ⬝ᵥ (M *ᵥ tensorPow (col U) k)) := by
    unfold dotProduct Matrix.mulVec dotProduct
    refine continuous_finsetSum _ (fun a _ => ?_)
    refine ((continuous_star.comp ((cont_tensor k a).comp col_continuous))).mul ?_
    exact continuous_finsetSum _ (fun b _ => continuous_const.mul ((cont_tensor k b).comp col_continuous))
  have hre := integral_re (integrable_cont _ hF)
  simp only [RCLike.re_to_complex] at hre
  rw [← hre]
  have hbound : ∀ U : Matrix.unitaryGroup ι ℂ,
      (star (tensorPow (col U) k) ⬝ᵥ (M *ᵥ tensorPow (col U) k)).re ≤
        1 / 3 + 2 / 3 * (col ⁻¹' N).indicator (fun _ => (1 : ℝ)) U := by
    intro U
    by_cases hU : U ∈ col ⁻¹' N
    · rw [Set.indicator_of_mem hU]
      have := form_le_one M hM1 _ (tensorPow_unit _ (col_unit U) k)
      linarith
    · rw [Set.indicator_of_notMem hU, mul_zero, add_zero]
      apply hrej _ (col_unit U)
      intro φ hφ
      have hfar : ¬ (1 - ε ≤ ‖braket (col U) φ‖ ^ 2) := fun h => hU ⟨φ, hφ, h⟩
      rw [braket_norm_comm]
      linarith
  have hint2 : Integrable (fun U : Matrix.unitaryGroup ι ℂ =>
      1 / 3 + 2 / 3 * (col ⁻¹' N).indicator (fun _ => (1 : ℝ)) U) (haarU ι) := by
    apply Integrable.add (integrable_const _)
    apply Integrable.const_mul
    exact (integrable_const (1 : ℝ)).indicator hpre
  calc ∫ U, (star (tensorPow (col U) k) ⬝ᵥ (M *ᵥ tensorPow (col U) k)).re ∂(haarU ι)
      ≤ ∫ U, (1 / 3 + 2 / 3 * (col ⁻¹' N).indicator (fun _ => (1 : ℝ)) U) ∂(haarU ι) :=
        integral_mono (integrable_cont _ (Complex.continuous_re.comp hF)) hint2 hbound
    _ = 1 / 3 + 2 / 3 * eta ι ε (PC C) := by
        rw [integral_add (integrable_const _) ((integrable_const (1 : ℝ)).indicator hpre |>.const_mul _),
          integral_const, integral_const_mul, integral_indicator hpre, integral_const]
        unfold eta
        rw [haarState_eq, Measure.map_apply col_continuous.measurable hNm]
        simp [Measure.real]

lemma phase_unit {ι : Type} [Fintype ι] [Nonempty ι] {q : ℕ} (c : ι → ZMod q) :
    IsUnitVec (phaseState c) := by
  unfold IsUnitVec phaseState
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have e : ∀ i, ‖((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℂ) * omegaPow q (c i)‖ ^ 2 =
      (Fintype.card ι : ℝ)⁻¹ := by
    intro i
    rw [norm_mul, norm_omegaPow, mul_one, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hn.le]
  simp only [e]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

lemma natcard_pos {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime] (C : Submodule (ZMod q) (ι → ZMod q)) :
    (0 : ℝ) < Nat.card C := by
  have : 0 < Nat.card C := Nat.card_pos
  exact_mod_cast this

lemma trace_rhoC {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (t : ℕ) : (rho C t).trace = 1 := by
  unfold rho
  rw [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  simp only [tensorPow_trace _ (phase_unit _)]
  rw [Finset.sum_const]
  simp only [Finset.card_univ, Fintype.card_eq_nat_card]
  rw [nsmul_eq_mul, mul_one]
  have hn : ((Nat.card C : ℕ) : ℂ) ≠ 0 := by
    have := (natcard_pos C).ne'
    exact_mod_cast this
  exact inv_mul_cancel₀ hn

lemma rhoC_herm {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (t : ℕ) : (rho C t).IsHermitian := by
  classical
  unfold rho
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  congr 1
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  · refine Finset.sum_congr rfl (fun v _ => ?_)
    exact proj_herm _

lemma accept_rhoC {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (ε : ℝ) (k s : ℕ)
    (M : Matrix (Fin k → ι) (Fin k → ι) ℂ) (hM : IsTester (PC C) ε k M) :
    2 / 3 ≤ (Mext k s M * rho C (k + s)).trace.re := by
  obtain ⟨-, -, hacc, -⟩ := hM
  unfold rho
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul]
  simp only [trace_mul_proj, Mext_form k s M _ (phase_unit _)]
  have hc : ((Nat.card C : ℂ))⁻¹ = (((Nat.card C : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.re_ofReal_mul, Complex.re_sum]
  have hcp := natcard_pos C
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.card_nsmul_le_sum _ _ (2 / 3 : ℝ)
    (fun v _ => hacc _ ⟨v.1, v.2, rfl⟩)) (inv_nonneg.mpr hcp.le))
  simp only [Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul]
  field_simp
  rfl

end L39


namespace L33

open TNTool Polynomial

lemma traceNorm_diag_real {κ : Type*} [Fintype κ] [DecidableEq κ] (μ : κ → ℝ) :
    traceNorm (Matrix.diagonal (fun i => ((μ i : ℝ) : ℂ))) = ∑ i, |μ i| := by
  have hH : (Matrix.diagonal (fun i => ((μ i : ℝ) : ℂ))).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  rw [traceNorm_eq_tnr _ hH, Matrix.charpoly_diagonal, tnr, Finset.prod_eq_multiset_prod]
  have : (Finset.univ.val.map fun i => (X - C ((μ i : ℝ) : ℂ))) =
      ((Finset.univ.val.map fun i => ((μ i : ℝ) : ℂ)).map fun a => X - C a) := by
    rw [Multiset.map_map]
    rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C, Multiset.map_map, Finset.sum_eq_multiset_sum]
  congr 1

lemma traceNorm_smul_herm {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ)
    (hA : A.IsHermitian) (c : ℝ) (hc : 0 ≤ c) :
    traceNorm ((c : ℂ) • A) = c * traceNorm A := by
  set U : Matrix κ κ ℂ := (hA.eigenvectorUnitary : Matrix κ κ ℂ) with hU
  have hUU' : star U * U = 1 := Unitary.star_mul_self_of_mem (hA.eigenvectorUnitary).2
  have hAd : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hcA : (c : ℂ) • A = U * Matrix.diagonal (fun i => ((c * hA.eigenvalues i : ℝ) : ℂ)) * star U := by
    have hdiag : Matrix.diagonal (fun i => ((c * hA.eigenvalues i : ℝ) : ℂ)) =
        (c : ℂ) • Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
    conv_lhs => rw [hAd]
  have hD : (Matrix.diagonal (fun i => ((c * hA.eigenvalues i : ℝ) : ℂ))).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  have hW : Uᴴ * U = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hUU'
  rw [hcA, Matrix.star_eq_conjTranspose, traceNorm_conj_isometry U hW _ hD, traceNorm_diag_real,
    traceNorm_eq_sum_abs A hA, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg hc]

lemma tnr_prod {σ : Type*} (s : Finset σ) (p : σ → ℂ[X]) (hp : ∀ i, (p i).Monic) :
    tnr (∏ i ∈ s, p i) = ∑ i ∈ s, tnr (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tnr]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, tnr_mul (hp a).ne_zero
      (Polynomial.monic_prod_of_monic _ _ (fun i _ => hp i)).ne_zero, ih]

lemma traceNorm_blockDiagonal {m o : Type*} [Fintype m] [DecidableEq m] [Fintype o] [DecidableEq o]
    (M : o → Matrix m m ℂ) (hM : ∀ k, (M k).IsHermitian) :
    traceNorm (Matrix.blockDiagonal M) = ∑ k, traceNorm (M k) := by
  have hH : (Matrix.blockDiagonal M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.blockDiagonal_conjTranspose]
    congr 1
    funext k
    exact (hM k).eq
  rw [traceNorm_eq_tnr _ hH]
  have hc : (Matrix.blockDiagonal M).charpoly = ∏ k, (M k).charpoly := by
    unfold Matrix.charpoly
    have : Matrix.charmatrix (Matrix.blockDiagonal M) =
        Matrix.blockDiagonal (fun k => Matrix.charmatrix (M k)) := by
      ext ⟨i, k⟩ ⟨j, k'⟩
      simp only [Matrix.charmatrix_apply, Matrix.blockDiagonal_apply]
      by_cases hk : k = k'
      · subst hk
        simp [Matrix.diagonal_apply]
      · simp [hk, Matrix.diagonal_apply]
    rw [this, Matrix.det_blockDiagonal]
  rw [hc, tnr_prod _ _ (fun k => Matrix.charpoly_monic _)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [traceNorm_eq_tnr _ (hM k)]

lemma plus_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℕ) (a b : Fin t → ι) :
    proj (tensorPow (plusState ι) t) a b = ((Fintype.card ι : ℂ) ^ t)⁻¹ := by
  unfold proj tensorPow plusState
  rw [Matrix.vecMulVec_apply, Pi.star_apply, Finset.prod_const, star_pow,
    Finset.card_univ, Fintype.card_fin, ← mul_pow]
  have h : ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℂ) * star ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℂ) =
      (Fintype.card ι : ℂ)⁻¹ := by
    have hs : star ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℂ) = ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℂ) := by
      rw [← Complex.ofReal_inv]
      exact Complex.conj_ofReal _
    rw [hs, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast
    rfl
  rw [h, inv_pow]

lemma rho_entry {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (V : Submodule (ZMod q) (ι → ZMod q)) (ℓ : ℕ) (M : Matrix (Fin ℓ) ι (ZMod q))
    (hM : IsGenMatrix M V) (t : ℕ) (a b : Fin t → ι) :
    rho V t a b = ((Fintype.card ι : ℂ) ^ t)⁻¹ *
      (if M *ᵥ (errVec a : ι → ZMod q) = M *ᵥ (errVec b : ι → ZMod q) then 1 else 0) := by
  rw [NoLowDegTest.fact_2_7, NoLowDegTest.lemma_2_9 V ℓ M hM t, Matrix.sum_apply]
  simp only [synProj, Matrix.mul_diagonal, Matrix.diagonal_mul, plus_entry]
  rw [Finset.sum_eq_single (M *ᵥ (errVec a : ι → ZMod q))]
  · by_cases h : M *ᵥ (errVec a : ι → ZMod q) = M *ᵥ (errVec b : ι → ZMod q)
    · rw [if_pos rfl, if_pos h.symm, if_pos h]
      ring
    · rw [if_pos rfl, if_neg (fun h' => h h'.symm), if_neg h]
      ring
  · intro s _ hs
    rw [if_neg (fun h => hs h.symm)]
    ring
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A generator matrix of `⊤` with `Fin`-indexed rows. -/
noncomputable def Mtop (ι : Type*) [Fintype ι] [DecidableEq ι] (q : ℕ) :
    Matrix (Fin (Fintype.card ι)) ι (ZMod q) :=
  fun i => Pi.single ((Fintype.equivFin ι).symm i) 1

lemma Mtop_gen (ι : Type*) [Fintype ι] [DecidableEq ι] (q : ℕ) [Fact q.Prime] :
    IsGenMatrix (Mtop ι q) (⊤ : Submodule (ZMod q) (ι → ZMod q)) := by
  unfold IsGenMatrix
  have hr : Set.range (Mtop ι q) = Set.range (Pi.basisFun (ZMod q) ι) := by
    ext v
    simp only [Set.mem_range, Pi.basisFun_apply]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨Fintype.equivFin ι j, ?_⟩
      show (Pi.single ((Fintype.equivFin ι).symm (Fintype.equivFin ι j)) (1 : ZMod q) : ι → ZMod q) =
        Pi.single j 1
      rw [Equiv.symm_apply_apply]
  rw [hr, (Pi.basisFun (ZMod q) ι).span_eq]

lemma Mtop_mulVec_apply (ι : Type*) [Fintype ι] [DecidableEq ι] (q : ℕ) (x : ι → ZMod q)
    (i : Fin (Fintype.card ι)) : (Mtop ι q *ᵥ x) i = x ((Fintype.equivFin ι).symm i) := by
  simp only [Matrix.mulVec, dotProduct]
  show ∑ j, (Pi.single ((Fintype.equivFin ι).symm i) (1 : ZMod q) : ι → ZMod q) j * x j = _
  simp [Pi.single_apply]

lemma Mtop_mulVec (ι : Type*) [Fintype ι] [DecidableEq ι] (q : ℕ) (x y : ι → ZMod q) :
    Mtop ι q *ᵥ x = Mtop ι q *ᵥ y ↔ x = y := by
  constructor
  · intro h
    funext j
    have := congrFun h (Fintype.equivFin ι j)
    rw [Mtop_mulVec_apply, Mtop_mulVec_apply, Equiv.symm_apply_apply] at this
    exact this
  · rintro rfl
    rfl

lemma traceNorm_zero'' {κ : Type*} [Fintype κ] [DecidableEq κ] :
    traceNorm (0 : Matrix κ κ ℂ) = 0 := by
  have : (0 : Matrix κ κ ℂ) = Matrix.diagonal (fun _ => (((0 : ℝ) : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero, Matrix.diagonal_zero]
  rw [this, traceNorm_diag_real]
  simp

/-- The multiplicity `N(x) = #{a : e(a) = x}`. -/
noncomputable def Nm {ι : Type*} [Fintype ι] [DecidableEq ι] (q t : ℕ) (x : ι → ZMod q) : ℕ :=
  (Finset.univ.filter fun a : Fin t → ι => (errVec a : ι → ZMod q) = x).card

/-- `N_s(x) = N(x) 1{Gx = s}`. -/
noncomputable def Ns {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (s : Fin k → ZMod q) (x : ι → ZMod q) : ℝ :=
  if G *ᵥ x = s then (Nm q t x : ℝ) else 0

/-- The block `K_s = n^{-t} (|√N_s⟩⟨√N_s| − diag N_s)`. -/
noncomputable def Kblk {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (s : Fin k → ZMod q) :
    Matrix (ι → ZMod q) (ι → ZMod q) ℂ :=
  fun x y => ((((Fintype.card ι : ℝ) ^ t)⁻¹ *
    (Real.sqrt (Ns G t s x) * Real.sqrt (Ns G t s y) - if x = y then Ns G t s x else 0) : ℝ) : ℂ)

lemma Kblk_herm {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (s : Fin k → ZMod q) : (Kblk G t s).IsHermitian := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  unfold Kblk
  rw [Complex.star_def, Complex.conj_ofReal]
  congr 1
  by_cases h : x = y
  · subst h; ring
  · rw [if_neg h, if_neg (Ne.symm h)]; ring

lemma nuMatrix_herm {X : Type*} [Fintype X] [DecidableEq X] (D : X → ℝ) :
    (nuMatrix D).IsHermitian := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  unfold nuMatrix
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]
    simp [mul_comm]

lemma Ns_le {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (s : Fin k → ZMod q) (x : ι → ZMod q) :
    Ns G t s x ≤ ((Finset.univ.filter fun a : Fin t → ι =>
      G *ᵥ (errVec a : ι → ZMod q) = s).card : ℝ) := by
  unfold Ns Nm
  split_ifs with h
  · exact_mod_cast Finset.card_le_card (fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [ha, h])
  · exact Nat.cast_nonneg _

lemma Ns_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (s : Fin k → ZMod q) (x : ι → ZMod q) :
    0 ≤ Ns G t s x := by
  unfold Ns
  split_ifs <;> simp

lemma block_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ} [NeZero q]
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (s : Fin k → ZMod q) :
    ((synProb G t s : ℝ) : ℂ) • nuMatrix (condLaw G t s) = Kblk G t s := by
  ext x y
  rw [Matrix.smul_apply, smul_eq_mul]
  unfold nuMatrix Kblk
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply]
  set T : ℝ := ((Finset.univ.filter fun a : Fin t → ι =>
      G *ᵥ (errVec a : ι → ZMod q) = s).card : ℝ) with hT
  set c : ℝ := ((Fintype.card ι : ℝ) ^ t)⁻¹ with hc
  have hS : synProb G t s = T * c := by
    unfold synProb; rw [div_eq_mul_inv]
  have hE : ∀ z, condLaw G t s z = Ns G t s z * c / (T * c) := by
    intro z
    unfold condLaw Ns errorProb Nm
    rw [hS]
    split_ifs
    · rw [div_eq_mul_inv ((Finset.univ.filter _).card : ℝ)]
    · simp
  have hc0 : 0 ≤ c := by positivity
  have hT0 : 0 ≤ T := by positivity
  have key : synProb G t s * (Real.sqrt (condLaw G t s x) * Real.sqrt (condLaw G t s y) -
      (if x = y then condLaw G t s x else 0)) =
      c * (Real.sqrt (Ns G t s x) * Real.sqrt (Ns G t s y) - if x = y then Ns G t s x else 0) := by
    rw [hS, hE x, hE y]
    rcases eq_or_lt_of_le hc0 with hc' | hc'
    · rw [← hc']; simp
    rcases eq_or_lt_of_le hT0 with hT' | hT'
    · have h1 : Ns G t s x = 0 := by
        have := Ns_le G t s x
        rw [← hT] at this
        linarith [Ns_nonneg G t s x]
      have h2 : Ns G t s y = 0 := by
        have := Ns_le G t s y
        rw [← hT] at this
        linarith [Ns_nonneg G t s y]
      rw [h1, h2, ← hT']
      simp
    have e1 : ∀ z, Ns G t s z * c / (T * c) = Ns G t s z / T := by
      intro z
      field_simp
    rw [e1, e1, Real.sqrt_div' _ hT'.le, Real.sqrt_div' _ hT'.le]
    have hsT2 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT'.le
    have hsT0 : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT').ne'
    split_ifs
    · field_simp
      simp only [hsT2]
      ring
    · field_simp
      simp only [hsT2]
      ring
  have := congrArg Complex.ofReal key
  rw [← this]
  push_cast
  split_ifs <;> push_cast <;> ring

/-- The index set `Y = {(x, s) : Gx = s, N(x) > 0}`. -/
def Ypred {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (p : (ι → ZMod q) × (Fin k → ZMod q)) : Prop :=
  G *ᵥ p.1 = p.2 ∧ 0 < Nm q t p.1

noncomputable instance Ypred_dec {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) : DecidablePred (Ypred G t) := fun p => by
  unfold Ypred
  infer_instance

/-- The isometry `W|x,s⟩ = N(x)^{-1/2} ∑_{e(a) = x} |a⟩`. -/
noncomputable def Wmat {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) : Matrix (Fin t → ι) {p // Ypred G t p} ℂ :=
  fun a p => if (errVec a : ι → ZMod q) = p.1.1 then (((Real.sqrt (Nm q t p.1.1))⁻¹ : ℝ) : ℂ) else 0

lemma Nm_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (q t : ℕ) (a : Fin t → ι) :
    0 < Nm q t (errVec a : ι → ZMod q) :=
  Finset.card_pos.mpr ⟨a, by simp⟩

/-- The point `(e(a), G e(a)) ∈ Y`. -/
def pt {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (a : Fin t → ι) : {p // Ypred G t p} :=
  ⟨((errVec a : ι → ZMod q), G *ᵥ (errVec a : ι → ZMod q)), rfl, Nm_pos q t a⟩

lemma Ypred_ext {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (p p' : {p // Ypred G t p}) (h : p.1.1 = p'.1.1) :
    p = p' := by
  apply Subtype.ext
  apply Prod.ext h
  rw [← p.2.1, ← p'.2.1, h]

lemma Wmat_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (a : Fin t → ι) (p : {p // Ypred G t p}) :
    Wmat G t a p = if p = pt G t a then
      (((Real.sqrt (Nm q t (errVec a : ι → ZMod q)))⁻¹ : ℝ) : ℂ) else 0 := by
  unfold Wmat
  by_cases h : (errVec a : ι → ZMod q) = p.1.1
  · have hp : p = pt G t a := Ypred_ext G t p (pt G t a) h.symm
    rw [if_pos h, if_pos hp, h]
  · have hp : p ≠ pt G t a := by
      intro hp
      apply h
      rw [hp]
      rfl
    rw [if_neg h, if_neg hp]

lemma Wmat_star {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (a : Fin t → ι) (p : {p // Ypred G t p}) :
    star (Wmat G t a p) = Wmat G t a p := by
  unfold Wmat
  split_ifs
  · rw [Complex.star_def, Complex.conj_ofReal]
  · simp

lemma Wmat_iso {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) : (Wmat G t)ᴴ * Wmat G t = 1 := by
  ext p p'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply]
  by_cases hpp : p = p'
  · subst hpp
    rw [if_pos rfl]
    have e : ∀ a, star (Wmat G t a p) * Wmat G t a p =
        if (errVec a : ι → ZMod q) = p.1.1 then (((Nm q t p.1.1 : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
      intro a
      unfold Wmat
      split_ifs
      · rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (Nat.cast_nonneg _)]
      · simp
    simp only [e]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hN : (Nm q t p.1.1 : ℝ) ≠ 0 := by
      have := p.2.2
      exact_mod_cast this.ne'
    have : ((Finset.univ.filter fun a : Fin t → ι => (errVec a : ι → ZMod q) = p.1.1).card : ℂ) =
        ((Nm q t p.1.1 : ℝ) : ℂ) := by
      unfold Nm
      push_cast
      rfl
    rw [this, ← Complex.ofReal_mul, mul_inv_cancel₀ hN, Complex.ofReal_one]
  · rw [if_neg hpp]
    apply Finset.sum_eq_zero
    intro a _
    unfold Wmat
    by_cases h1 : (errVec a : ι → ZMod q) = p.1.1
    · by_cases h2 : (errVec a : ι → ZMod q) = p'.1.1
      · exact absurd (Ypred_ext G t p p' (h1.symm.trans h2)) hpp
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1]
      simp

lemma Ns_zero_of_not {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (y : (ι → ZMod q) × (Fin k → ZMod q))
    (hy : ¬ Ypred G t y) : Ns G t y.2 y.1 = 0 := by
  unfold Ns
  split_ifs with h
  · have : ¬ 0 < Nm q t y.1 := fun h' => hy ⟨h, h'⟩
    have h0 : Nm q t y.1 = 0 := by omega
    rw [h0, Nat.cast_zero]
  · rfl

lemma BD_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) (x y : (ι → ZMod q) × (Fin k → ZMod q))
    (hy : ¬ Ypred G t y) : Matrix.blockDiagonal (Kblk G t) x y = 0 := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  rw [Matrix.blockDiagonal_apply]
  simp only
  split_ifs with h
  · subst h
    have h0 := Ns_zero_of_not G t (y1, x2) hy
    simp only at h0
    unfold Kblk
    rw [h0, Real.sqrt_zero, mul_zero]
    by_cases hxy : x1 = y1
    · subst hxy
      rw [if_pos rfl, h0]
      simp
    · rw [if_neg hxy]
      simp
  · rfl

lemma BD_herm {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) : (Matrix.blockDiagonal (Kblk G t)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.blockDiagonal_conjTranspose]
  congr 1
  funext s
  exact (Kblk_herm G t s).eq

lemma trace_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {q k : ℕ} [NeZero q]
    (G : Matrix (Fin k) ι (ZMod q)) (t : ℕ) :
    traceNorm ((Matrix.blockDiagonal (Kblk G t)).submatrix
      (Subtype.val : {p // Ypred G t p} → _) Subtype.val) =
      traceNorm (Matrix.blockDiagonal (Kblk G t)) := by
  classical
  rw [traceNorm_two_block (Matrix.blockDiagonal (Kblk G t)) (BD_herm G t) (Ypred G t)
    (fun x y _ hy => BD_zero G t x y hy)]
  have hz : (Matrix.blockDiagonal (Kblk G t)).submatrix
      (Subtype.val : {p // ¬ Ypred G t p} → _) (Subtype.val : {p // ¬ Ypred G t p} → _) = 0 := by
    ext x y
    rw [Matrix.submatrix_apply, Matrix.zero_apply]
    exact BD_zero G t x.1 y.1 y.2
  rw [hz, traceNorm_zero'', add_zero]

lemma real_id1 (Na Nb c : ℝ) (ha : 0 < Na) (hb : 0 < Nb) :
    (Real.sqrt Na)⁻¹ * (c * (Real.sqrt Na * Real.sqrt Nb - 0)) * (Real.sqrt Nb)⁻¹ = c := by
  have h1 : Real.sqrt Na ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have h2 : Real.sqrt Nb ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  field_simp
  ring

lemma real_id2 (Na c : ℝ) (ha : 0 < Na) :
    (Real.sqrt Na)⁻¹ * (c * (Real.sqrt Na * Real.sqrt Na - Na)) * (Real.sqrt Na)⁻¹ = 0 := by
  rw [Real.mul_self_sqrt ha.le, sub_self, mul_zero, mul_zero, zero_mul]

lemma D_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (k : ℕ) (G : Matrix (Fin k) ι (ZMod q))
    (hG : IsGenMatrix G C) (t : ℕ) (a b : Fin t → ι) :
    (rho C t - rho (⊤ : Submodule (ZMod q) (ι → ZMod q)) t) a b =
      ∑ j : {p // Ypred G t p}, (∑ i : {p // Ypred G t p}, Wmat G t a i *
        Matrix.blockDiagonal (Kblk G t) i.1 j.1) * star (Wmat G t b j) := by
  rw [Matrix.sub_apply, rho_entry C k G hG t a b,
    rho_entry ⊤ (Fintype.card ι) (Mtop ι q) (Mtop_gen ι q) t a b]
  simp only [Wmat_star]
  simp only [Wmat_apply]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [pt, Matrix.blockDiagonal_apply]
  have hNa : (0 : ℝ) < Nm q t (errVec a : ι → ZMod q) := by exact_mod_cast Nm_pos q t a
  have hNb : (0 : ℝ) < Nm q t (errVec b : ι → ZMod q) := by exact_mod_cast Nm_pos q t b
  by_cases hG' : G *ᵥ (errVec a : ι → ZMod q) = G *ᵥ (errVec b : ι → ZMod q)
  · rw [if_pos hG', if_pos hG']
    unfold Kblk Ns
    rw [if_pos rfl, if_pos hG'.symm]
    by_cases he : (errVec a : ι → ZMod q) = errVec b
    · rw [if_pos he, if_pos ((Mtop_mulVec ι q _ _).mpr he)]
      rw [← he, ← Complex.ofReal_mul, ← Complex.ofReal_mul, real_id2 _ _ hNa]
      simp
    · rw [if_neg he, if_neg (fun h => he ((Mtop_mulVec ι q _ _).mp h))]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, real_id1 _ _ _ hNa hNb]
      push_cast
      ring
  · rw [if_neg hG', if_neg hG']
    have he : ¬ Mtop ι q *ᵥ (errVec a : ι → ZMod q) = Mtop ι q *ᵥ errVec b := by
      intro h
      apply hG'
      rw [(Mtop_mulVec ι q _ _).mp h]
    rw [if_neg he]
    simp

end L33


namespace L323

open TNTool

lemma traceNorm_psd {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ)
    (hA : A.PosSemidef) : traceNorm A = (A.trace).re := by
  rw [traceNorm_eq_sum_abs A hA.1, hA.1.trace_eq_sum_eigenvalues]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [abs_of_nonneg (hA.eigenvalues_nonneg i)]
  simp

lemma diag_conj_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (D : Matrix κ κ ℂ)
    (hD : D.IsHermitian) (i : κ) :
    ((star (hD.eigenvectorUnitary : Matrix κ κ ℂ)) * D * (hD.eigenvectorUnitary : Matrix κ κ ℂ)) i i =
      (hD.eigenvalues i : ℂ) := by
  have h := hD.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at h
  rw [h]
  simp

lemma traceNorm_sub_le {κ : Type*} [Fintype κ] [DecidableEq κ] (A B : Matrix κ κ ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    traceNorm (A - B) ≤ (A.trace).re + (B.trace).re := by
  have hD : (A - B).IsHermitian := hA.1.sub hB.1
  set U : Matrix κ κ ℂ := (hD.eigenvectorUnitary : Matrix κ κ ℂ) with hU
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem (hD.eigenvectorUnitary).2
  have hA' : (star U * A * U).PosSemidef := by
    have := hA.conjTranspose_mul_mul_same U
    rwa [Matrix.star_eq_conjTranspose]
  have hB' : (star U * B * U).PosSemidef := by
    have := hB.conjTranspose_mul_mul_same U
    rwa [Matrix.star_eq_conjTranspose]
  rw [traceNorm_eq_sum_abs _ hD]
  have htrA : (A.trace).re = ∑ i, ((star U * A * U) i i).re := by
    rw [← Complex.re_sum]
    congr 1
    have : (star U * A * U).trace = A.trace := by
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    rw [← this]
    rfl
  have htrB : (B.trace).re = ∑ i, ((star U * B * U) i i).re := by
    rw [← Complex.re_sum]
    congr 1
    have : (star U * B * U).trace = B.trace := by
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    rw [← this]
    rfl
  rw [htrA, htrB, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have e : (hD.eigenvalues i : ℂ) = (star U * A * U) i i - (star U * B * U) i i := by
    rw [← diag_conj_eq (A - B) hD i, Matrix.mul_sub, Matrix.sub_mul]
    rfl
  have ha := hA'.diag_nonneg (i := i)
  have hb := hB'.diag_nonneg (i := i)
  have hare : 0 ≤ ((star U * A * U) i i).re := (Complex.nonneg_iff.mp ha).1
  have hbre : 0 ≤ ((star U * B * U) i i).re := (Complex.nonneg_iff.mp hb).1
  have hre : hD.eigenvalues i = ((star U * A * U) i i).re - ((star U * B * U) i i).re := by
    have := congrArg Complex.re e
    simpa using this
  rw [hre]
  rw [abs_le]
  constructor <;> linarith

end L323


namespace L37

open TNTool L39 L33 L323 QAdvFew.PoQOracle.Supplement

instance haarU_inv (ι : Type) [Fintype ι] [DecidableEq ι] : (haarU ι).IsMulLeftInvariant := by
  unfold haarU
  infer_instance

lemma col_mul {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (V U : Matrix.unitaryGroup ι ℂ) :
    L39.col (V * U) = (V : Matrix ι ι ℂ) *ᵥ L39.col U := by
  funext i
  unfold L39.col
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Matrix.mulVec, dotProduct]

lemma haar_inv {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (V : Matrix.unitaryGroup ι ℂ) (f : (ι → ℂ) → E) :
    ∫ U, f (L39.col U) ∂(haarU ι) = ∫ U, f ((V : Matrix ι ι ℂ) *ᵥ L39.col U) ∂(haarU ι) := by
  have := integral_mul_left_eq_self (μ := haarU ι) (fun U => f (L39.col U)) V
  simp only [col_mul] at this
  exact this.symm

/-- The diagonal unitary of a unit-modulus phase vector. -/
lemma diag_mem {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    Matrix.diagonal z ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', hz i]
  simp

/-- The permutation unitary `|i⟩ ↦ |σ i⟩`. -/
def permM {ι : Type} [DecidableEq ι] (σ : Equiv.Perm ι) : Matrix ι ι ℂ :=
  fun i j => if j = σ.symm i then 1 else 0

lemma permM_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) (v : ι → ℂ) :
    permM σ *ᵥ v = fun i => v (σ.symm i) := by
  funext i
  simp [permM, Matrix.mulVec, dotProduct]

lemma permM_mem {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    permM σ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, permM]
  rw [Finset.sum_eq_single (σ j)]
  · simp only [Equiv.symm_apply_apply, if_true, star_one, one_mul]
    by_cases h : j = k
    · subst h; simp
    · rw [if_neg (fun h' => h (by rw [h']; try simp)), if_neg h]
  · intro b _ hb
    rw [if_neg (fun h' => hb (by rw [h']; simp))]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma tensor_permM {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) (ψ : ι → ℂ) (t : ℕ)
    (a : Fin t → ι) : tensorPow (permM σ *ᵥ ψ) t a = tensorPow ψ t (fun j => σ.symm (a j)) := by
  unfold tensorPow
  rw [permM_mulVec]

lemma rhoH_perm {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (t : ℕ) (σ : Equiv.Perm ι)
    (a b : Fin t → ι) :
    rhoHaar ι t a b = rhoHaar ι t (fun j => σ.symm (a j)) (fun j => σ.symm (b j)) := by
  have h1 := haar_inv ⟨permM σ, permM_mem σ⟩ (fun ψ : ι → ℂ => proj (tensorPow ψ t) a b)
  simp only at h1
  rw [rhoHaar_entry, rhoHaar_entry, h1]
  congr 1
  funext U
  unfold proj
  simp only [Matrix.vecMulVec_apply, Pi.star_apply]
  rw [tensor_permM, tensor_permM]

/-- Occupation count. -/
def cnt {ι : Type} [DecidableEq ι] {t : ℕ} (a : Fin t → ι) (i : ι) : ℕ :=
  (Finset.univ.filter fun j => a j = i).card

lemma prod_update {ι : Type} [DecidableEq ι] {t : ℕ} (a : Fin t → ι) (i : ι) (w : ℂ) :
    ∏ j, Function.update (fun _ : ι => (1 : ℂ)) i w (a j) = w ^ cnt a i := by
  rw [cnt, ← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  by_cases h : a j = i
  · rw [if_pos h, h, Function.update_self]
  · rw [if_neg h, Function.update_of_ne h]

lemma rhoH_cnt {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (t : ℕ) (a b : Fin t → ι)
    (i : ι) (h : cnt a i ≠ cnt b i) : rhoHaar ι t a b = 0 := by
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((t + 1 : ℕ) : ℂ)) with hw
  have hprim : IsPrimitiveRoot w (t + 1) := Complex.isPrimitiveRoot_exp (t + 1) (by omega)
  have hwn : ‖w‖ = 1 := hprim.norm'_eq_one (by omega)
  set z : ι → ℂ := Function.update (fun _ => 1) i w with hz
  have hz1 : ∀ x, ‖z x‖ = 1 := by
    intro x
    by_cases hx : x = i
    · subst hx; rw [hz, Function.update_self]; exact hwn
    · rw [hz, Function.update_of_ne hx]; simp
  have key : rhoHaar ι t a b = w ^ cnt a i * star (w ^ cnt b i) * rhoHaar ι t a b := by
    have h1 := haar_inv ⟨Matrix.diagonal z, diag_mem z hz1⟩ (fun ψ : ι → ℂ => proj (tensorPow ψ t) a b)
    simp only at h1
    rw [rhoHaar_entry]
    conv_lhs => rw [h1]
    rw [← integral_const_mul]
    congr 1
    funext U
    unfold proj tensorPow
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec_diagonal]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, star_mul', prod_update, prod_update]
    ring
  have hstar : star w * w = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hwn]; simp
  have key2 : (w ^ cnt b i - w ^ cnt a i) * rhoHaar ι t a b = 0 := by
    have : w ^ cnt b i * rhoHaar ι t a b = w ^ cnt a i * rhoHaar ι t a b := by
      conv_lhs => rw [key]
      rw [star_pow]
      calc w ^ cnt b i * (w ^ cnt a i * star w ^ cnt b i * rhoHaar ι t a b)
          = w ^ cnt a i * (star w * w) ^ cnt b i * rhoHaar ι t a b := by ring
        _ = w ^ cnt a i * rhoHaar ι t a b := by rw [hstar, one_pow, mul_one]
    rw [sub_mul, this, sub_self]
  rcases mul_eq_zero.mp key2 with h1 | h1
  · exfalso
    apply h
    have ha : cnt a i < t + 1 := by
      have := Finset.card_le_univ (Finset.univ.filter fun j => a j = i)
      rw [Fintype.card_fin] at this
      unfold cnt; omega
    have hb : cnt b i < t + 1 := by
      have := Finset.card_le_univ (Finset.univ.filter fun j => b j = i)
      rw [Fintype.card_fin] at this
      unfold cnt; omega
    exact (hprim.pow_inj hb ha (sub_eq_zero.mp h1)).symm
  · exact h1

lemma exists_perm {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ} (a a' : Fin t → ι)
    (ha : Function.Injective a) (ha' : Function.Injective a') :
    ∃ σ : Equiv.Perm ι, ∀ j, σ (a j) = a' j := by
  classical
  let e : {x // x ∈ Set.range a} ≃ {x // x ∈ Set.range a'} :=
    (Equiv.ofInjective a ha).symm.trans (Equiv.ofInjective a' ha')
  have hcard : Fintype.card {x // ¬ x ∈ Set.range a} = Fintype.card {x // ¬ x ∈ Set.range a'} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_congr e]
  let f := Fintype.equivOfCardEq hcard
  refine ⟨Equiv.subtypeCongr e f, fun j => ?_⟩
  have hm : a j ∈ Set.range a := ⟨j, rfl⟩
  simp only [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hm,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl, e]
  rw [Equiv.ofInjective_symm_apply]
  rfl

lemma rhoH_diag_const {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (t : ℕ) (a a' : Fin t → ι)
    (ha : Function.Injective a) (ha' : Function.Injective a') :
    rhoHaar ι t a a = rhoHaar ι t a' a' := by
  obtain ⟨σ, hσ⟩ := exists_perm a a' ha ha'
  rw [rhoH_perm t σ a' a']
  have : (fun j => σ.symm (a' j)) = a := by
    funext j
    rw [← hσ j, Equiv.symm_apply_apply]
  rw [this]

lemma rhoH_same_range {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (t : ℕ) (a b : Fin t → ι)
    (ha : Function.Injective a) (hb : Function.Injective b) (hr : Set.range a = Set.range b) :
    rhoHaar ι t a b = rhoHaar ι t a a := by
  let π : Equiv.Perm (Fin t) :=
    (Equiv.ofInjective b hb).trans ((Equiv.setCongr hr.symm).trans (Equiv.ofInjective a ha).symm)
  have hπ : ∀ j, a (π j) = b j := by
    intro j
    have := Equiv.apply_ofInjective_symm ha ((Equiv.setCongr hr.symm) ((Equiv.ofInjective b hb) j))
    simpa [π] using this
  have hb' : ∀ ψ : ι → ℂ, tensorPow ψ t b = tensorPow ψ t a := by
    intro ψ
    unfold tensorPow
    rw [← Equiv.prod_comp π (fun j => ψ (a j))]
    simp only [hπ]
  rw [rhoHaar_entry, rhoHaar_entry]
  congr 1
  funext U
  unfold proj
  simp only [Matrix.vecMulVec_apply, Pi.star_apply]
  rw [hb']

lemma errVec_apply {ι : Type} [Fintype ι] [DecidableEq ι] {q t : ℕ} (a : Fin t → ι) (i : ι) :
    (errVec a : ι → ZMod q) i = (cnt a i : ZMod q) := by
  unfold errVec cnt
  rw [Finset.sum_apply]
  simp only [Pi.single_apply]
  rw [Finset.sum_boole]
  congr 2
  ext j
  simp [eq_comm]

lemma cnt_inj {ι : Type} [DecidableEq ι] {t : ℕ} (a : Fin t → ι) (ha : Function.Injective a) (i : ι) :
    cnt a i = if i ∈ Set.range a then 1 else 0 := by
  unfold cnt
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [Finset.card_eq_one]
    refine ⟨j, ?_⟩
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h' => ha h', fun h' => h' ▸ rfl⟩
  · rw [Finset.card_eq_zero]
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun h' => h ⟨j, h'⟩

lemma cnt_pos_of_ne {ι : Type} [DecidableEq ι] {t : ℕ} (b : Fin t → ι) (i : ι) (h : cnt b i ≠ 0) :
    i ∈ Set.range b := by
  unfold cnt at h
  obtain ⟨j, hj⟩ := Finset.card_ne_zero.mp h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact ⟨j, hj⟩

lemma errVec_eq_iff {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime] {t : ℕ}
    (a b : Fin t → ι) (ha : Function.Injective a) :
    (errVec b : ι → ZMod q) = errVec a ↔ Function.Injective b ∧ Set.range b = Set.range a := by
  classical
  constructor
  · intro h
    have hsub : Finset.univ.image a ⊆ Finset.univ.image b := by
      intro i hi
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hi ⊢
      obtain ⟨j, rfl⟩ := hi
      have h1 := congrFun h (a j)
      rw [errVec_apply, errVec_apply, cnt_inj a ha, if_pos ⟨j, rfl⟩] at h1
      have h2 : cnt b (a j) ≠ 0 := by
        intro h0
        rw [h0, Nat.cast_zero, Nat.cast_one] at h1
        exact zero_ne_one h1
      obtain ⟨j', hj'⟩ := cnt_pos_of_ne b (a j) h2
      exact ⟨j', hj'⟩
    have hca : (Finset.univ.image a).card = t := by
      rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
    have hcb : (Finset.univ.image b).card ≤ t := by
      have := Finset.card_image_le (s := (Finset.univ : Finset (Fin t))) (f := b)
      rwa [Finset.card_univ, Fintype.card_fin] at this
    have heq : Finset.univ.image a = Finset.univ.image b :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hcb' : (Finset.univ.image b).card = (Finset.univ : Finset (Fin t)).card := by
      rw [← heq, hca, Finset.card_univ, Fintype.card_fin]
    have hinj : Set.InjOn b (Finset.univ : Finset (Fin t)) := Finset.card_image_iff.mp hcb'
    refine ⟨fun x y hxy => hinj (by simp) (by simp) hxy, ?_⟩
    have := congrArg (fun s : Finset ι => (s : Set ι)) heq
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at this
    exact this.symm
  · rintro ⟨hb, hr⟩
    funext i
    rw [errVec_apply, errVec_apply, cnt_inj a ha, cnt_inj b hb]
    by_cases h : i ∈ Set.range a
    · rw [if_pos h, if_pos (hr ▸ h)]
    · rw [if_neg h, if_neg (fun h' => h (hr ▸ h'))]

lemma pair_sum {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ} (w : ι → ℝ) (hs : ∑ i, w i = 1)
    (l l' : Fin t) (hll : l ≠ l') :
    ∑ a : Fin t → ι, (if a l = a l' then ∏ j, w (a j) else 0) = ∑ i, w i ^ 2 := by
  classical
  let f : ι → Fin t → ι → ℝ := fun i j x => if j = l ∨ j = l' then (if x = i then w x else 0) else w x
  have e1 : ∀ a : Fin t → ι, (if a l = a l' then ∏ j, w (a j) else 0) = ∑ i, ∏ j, f i j (a j) := by
    intro a
    by_cases h : a l = a l'
    · rw [if_pos h, Finset.sum_eq_single (a l)]
      · refine Finset.prod_congr rfl (fun j _ => ?_)
        simp only [f]
        split_ifs with h1 h2
        · rfl
        · exfalso; rcases h1 with h1 | h1
          · exact h2 (h1 ▸ rfl)
          · exact h2 (h1 ▸ h.symm)
        · rfl
      · intro i _ hi
        apply Finset.prod_eq_zero (Finset.mem_univ l)
        simp only [f, true_or, if_true]
        rw [if_neg (fun h' => hi h'.symm)]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : a l = i
      · apply Finset.prod_eq_zero (Finset.mem_univ l')
        simp only [f, or_true, if_true]
        rw [if_neg (fun h' => h (hi.trans h'.symm))]
      · apply Finset.prod_eq_zero (Finset.mem_univ l)
        simp only [f, true_or, if_true]
        rw [if_neg hi]
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have e2 := (Finset.prod_univ_sum (fun _ : Fin t => (Finset.univ : Finset ι)) (fun j x => f i j x)).symm
  rw [Fintype.piFinset_univ] at e2
  rw [e2]
  have e3 : ∀ j, ∑ x, f i j x = if j = l ∨ j = l' then w i else 1 := by
    intro j
    simp only [f]
    split_ifs
    · rw [Finset.sum_ite_eq']; simp
    · exact hs
  simp only [e3]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  have : (Finset.univ.filter fun j : Fin t => j = l ∨ j = l') = {l, l'} := by
    ext j; simp
  rw [this, Finset.card_pair hll]

lemma noninj_le {ι : Type} [Fintype ι] [DecidableEq ι] (t : ℕ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) :
    ∑ a : Fin t → ι, (if Function.Injective a then 0 else ∏ j, w (a j)) ≤
      ((t : ℝ) * ((t : ℝ) - 1) / 2) * ∑ i, w i ^ 2 := by
  classical
  set P := (Finset.univ : Finset (Fin t)).offDiag with hP
  have hle : ∀ a : Fin t → ι, (if Function.Injective a then 0 else ∏ j, w (a j)) ≤
      (1 / 2 : ℝ) * ∑ p ∈ P, (if a p.1 = a p.2 then ∏ j, w (a j) else 0) := by
    intro a
    have hnn : ∀ p ∈ P, 0 ≤ (if a p.1 = a p.2 then ∏ j, w (a j) else 0) := by
      intro p _
      split_ifs
      · exact Finset.prod_nonneg (fun j _ => hw _)
      · exact le_refl _
    split_ifs with hinj
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg hnn)
    · obtain ⟨x, y, hxy, hne⟩ : ∃ x y, a x = a y ∧ x ≠ y := by
        by_contra hc
        push Not at hc
        exact hinj (fun x y h => hc x y h)
      have hsub : ({(x, y), (y, x)} : Finset (Fin t × Fin t)) ⊆ P := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · simp [hP, hne]
        · simp [hP, Ne.symm hne]
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hnn p hp)
      have hpair : (x, y) ≠ (y, x) := by
        intro h; exact hne (Prod.mk.inj h).1
      rw [Finset.sum_pair hpair] at h2
      simp only [if_pos hxy, if_pos hxy.symm] at h2
      linarith
  calc ∑ a : Fin t → ι, (if Function.Injective a then 0 else ∏ j, w (a j))
      ≤ ∑ a : Fin t → ι, (1 / 2 : ℝ) * ∑ p ∈ P, (if a p.1 = a p.2 then ∏ j, w (a j) else 0) :=
        Finset.sum_le_sum (fun a _ => hle a)
    _ = (1 / 2 : ℝ) * ∑ p ∈ P, ∑ a : Fin t → ι, (if a p.1 = a p.2 then ∏ j, w (a j) else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (1 / 2 : ℝ) * ∑ p ∈ P, ∑ i, w i ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl (fun p hp => ?_)
        have hp' : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
        exact pair_sum w hs p.1 p.2 hp'
    _ = ((t : ℝ) * ((t : ℝ) - 1) / 2) * ∑ i, w i ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, hP, Finset.offDiag_card, Finset.card_univ,
          Fintype.card_fin]
        rcases Nat.eq_zero_or_pos t with ht | ht
        · subst ht; simp
        · have : t ≤ t * t := Nat.le_mul_self t
          push_cast [this]
          ring

/-- The vector `u = 2e_{i0} + e_{j0}`. -/
def uvec {ι : Type} [DecidableEq ι] (i0 j0 : ι) : ι → ℂ :=
  fun x => if x = i0 then 2 else if x = j0 then 1 else 0

lemma uvec_dot {ι : Type} [Fintype ι] [DecidableEq ι] (i0 j0 : ι) (hij : i0 ≠ j0) (v : ι → ℂ) :
    star (uvec i0 j0) ⬝ᵥ v = 2 * v i0 + v j0 := by
  rw [dotProduct, Finset.sum_eq_add i0 j0 hij]
  · simp [uvec, Ne.symm hij]
  · intro y _ hy
    simp [uvec, hy.1, hy.2]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The Householder reflection `H = I − (2/5) u u†`. -/
noncomputable def houseM {ι : Type} [Fintype ι] [DecidableEq ι] (i0 j0 : ι) : Matrix ι ι ℂ :=
  1 - ((2 / 5 : ℂ)) • Matrix.vecMulVec (uvec i0 j0) (star (uvec i0 j0))

lemma vmv_mulVec {ι : Type} [Fintype ι] (u v w : ι → ℂ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  funext x
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  ring

lemma vmv_mul {ι : Type} [Fintype ι] (u v w z : ι → ℂ) :
    Matrix.vecMulVec u v * Matrix.vecMulVec w z = (v ⬝ᵥ w) • Matrix.vecMulVec u z := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

lemma houseM_mem {ι : Type} [Fintype ι] [DecidableEq ι] (i0 j0 : ι) (hij : i0 ≠ j0) :
    houseM i0 j0 ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hP : (Matrix.vecMulVec (uvec i0 j0) (star (uvec i0 j0)))ᴴ =
      Matrix.vecMulVec (uvec i0 j0) (star (uvec i0 j0)) := by
    rw [Matrix.conjTranspose_vecMulVec, star_star]
  have h5 : star (uvec i0 j0) ⬝ᵥ uvec i0 j0 = 5 := by
    rw [uvec_dot i0 j0 hij]
    simp [uvec, Ne.symm hij]
    norm_num
  have hs : star ((2 / 5 : ℂ)) = 2 / 5 := by
    rw [show ((2 / 5 : ℂ)) = (((2 / 5 : ℝ)) : ℂ) by push_cast; ring]
    exact Complex.conj_ofReal _
  have hstar : star (houseM i0 j0) = houseM i0 j0 := by
    unfold houseM
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, hP, hs]
  rw [hstar]
  unfold houseM
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, vmv_mul, h5, smul_smul, smul_smul]
  have : (2 / 5 : ℂ) * (2 / 5) * 5 = 2 / 5 + 2 / 5 := by ring
  rw [this, add_smul]
  abel

lemma houseM_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] (i0 j0 : ι) (hij : i0 ≠ j0) (v : ι → ℂ) :
    (houseM i0 j0 *ᵥ v) i0 = Complex.ofReal (-(3 / 5)) * v i0 + Complex.ofReal (-(4 / 5)) * v j0 := by
  unfold houseM
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vmv_mulVec, uvec_dot i0 j0 hij]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, uvec]
  push_cast
  ring

section Moments

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

lemma cont_colI (i : ι) : Continuous (fun U : Matrix.unitaryGroup ι ℂ => L39.col U i) :=
  (continuous_apply i).comp col_continuous

lemma cont_N (i : ι) : Continuous (fun U : Matrix.unitaryGroup ι ℂ => Complex.normSq (L39.col U i)) :=
  Complex.continuous_normSq.comp (cont_colI i)

/-- Fourth moment `E|ψ_i|⁴`. -/
noncomputable def m4 (i : ι) : ℝ := ∫ U, Complex.normSq (L39.col U i) ^ 2 ∂(haarU ι)

/-- Mixed moment `E|ψ_i|²|ψ_j|²`. -/
noncomputable def m22 (i j : ι) : ℝ :=
  ∫ U, Complex.normSq (L39.col U i) * Complex.normSq (L39.col U j) ∂(haarU ι)

lemma m4_perm (i i' : ι) : m4 i = m4 i' := by
  have h := haar_inv ⟨permM (Equiv.swap i i'), permM_mem _⟩
    (fun ψ : ι → ℂ => Complex.normSq (ψ i) ^ 2)
  simp only [permM_mulVec] at h
  unfold m4
  rw [h]
  simp

lemma inj_pair {a b : ι} (h : a ≠ b) : Function.Injective ![a, b] := by
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp_all [eq_comm]

lemma m22_perm (i j i' j' : ι) (hij : i ≠ j) (hij' : i' ≠ j') : m22 i j = m22 i' j' := by
  obtain ⟨σ, hσ⟩ := exists_perm ![i', j'] ![i, j] (inj_pair hij') (inj_pair hij)
  have h1 : σ.symm i = i' := by
    have := hσ 0
    simp only [Matrix.cons_val_zero] at this
    rw [← this, Equiv.symm_apply_apply]
  have h2 : σ.symm j = j' := by
    have := hσ 1
    have e1 : (![i', j'] : Fin 2 → ι) 1 = j' := rfl
    have e2 : (![i, j] : Fin 2 → ι) 1 = j := rfl
    rw [e1, e2] at this
    rw [← this, Equiv.symm_apply_apply]
  have h := haar_inv ⟨permM σ, permM_mem σ⟩
    (fun ψ : ι → ℂ => Complex.normSq (ψ i) * Complex.normSq (ψ j))
  simp only [permM_mulVec, h1, h2] at h
  unfold m22
  exact h

lemma sumN (U : Matrix.unitaryGroup ι ℂ) : ∑ i, Complex.normSq (L39.col U i) = 1 := by
  have := col_unit U
  unfold IsUnitVec at this
  rw [← this]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.normSq_eq_norm_sq]

lemma sum_moments : ∑ i : ι, ∑ j : ι, m22 i j = 1 := by
  unfold m22
  have hint : ∀ i j : ι, Integrable (fun U : Matrix.unitaryGroup ι ℂ =>
      Complex.normSq (L39.col U i) * Complex.normSq (L39.col U j)) (haarU ι) :=
    fun i j => integrable_cont _ ((cont_N i).mul (cont_N j))
  simp only [← integral_finsetSum _ (fun j _ => hint _ j)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  have e : ∀ U : Matrix.unitaryGroup ι ℂ, ∑ i, ∑ j, Complex.normSq (L39.col U i) *
      Complex.normSq (L39.col U j) = 1 := by
    intro U
    rw [← Finset.sum_mul_sum, sumN, one_mul]
  simp only [e]
  rw [integral_const]
  simp

lemma normSq_lin (α β : ℝ) (a b : ℂ) :
    Complex.normSq ((α : ℂ) * a + (β : ℂ) * b) =
      α ^ 2 * Complex.normSq a + β ^ 2 * Complex.normSq b + 2 * (α * β) * (a * (starRingEnd ℂ) b).re := by
  rw [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_ofReal, map_mul, Complex.conj_ofReal]
  have : ((α : ℂ) * a * ((β : ℂ) * (starRingEnd ℂ) b)).re = α * β * (a * (starRingEnd ℂ) b).re := by
    rw [show (α : ℂ) * a * ((β : ℂ) * (starRingEnd ℂ) b) = ((α * β : ℝ) : ℂ) * (a * (starRingEnd ℂ) b) by
      push_cast; ring]
    rw [Complex.re_ofReal_mul]
  rw [this]
  ring

lemma phase_neg (i0 j0 : ι) (hij : i0 ≠ j0) (c1 c2 : ℝ) :
    ∫ U, (c1 * Complex.normSq (L39.col U i0) + c2 * Complex.normSq (L39.col U j0)) *
      (L39.col U i0 * (starRingEnd ℂ) (L39.col U j0)).re ∂(haarU ι) = 0 := by
  set z : ι → ℂ := Function.update (fun _ => 1) i0 (-1) with hz
  have hz1 : ∀ x, ‖z x‖ = 1 := by
    intro x
    by_cases hx : x = i0
    · subst hx; rw [hz, Function.update_self]; simp
    · rw [hz, Function.update_of_ne hx]; simp
  have h := haar_inv ⟨Matrix.diagonal z, diag_mem z hz1⟩
    (fun ψ : ι → ℂ => (c1 * Complex.normSq (ψ i0) + c2 * Complex.normSq (ψ j0)) *
      (ψ i0 * (starRingEnd ℂ) (ψ j0)).re)
  simp only [Matrix.mulVec_diagonal] at h
  have zi : z i0 = -1 := by rw [hz, Function.update_self]
  have zj : z j0 = 1 := by rw [hz, Function.update_of_ne (Ne.symm hij)]
  simp only [zi, zj, neg_one_mul, one_mul, Complex.normSq_neg, neg_mul, Complex.neg_re,
    mul_neg] at h
  rw [integral_neg] at h
  linarith

lemma phase_I (i0 j0 : ι) (hij : i0 ≠ j0) :
    ∫ U, ((L39.col U i0 * (starRingEnd ℂ) (L39.col U j0)).re) ^ 2 ∂(haarU ι) =
      ∫ U, ((L39.col U i0 * (starRingEnd ℂ) (L39.col U j0)).im) ^ 2 ∂(haarU ι) := by
  set z : ι → ℂ := Function.update (fun _ => 1) i0 Complex.I with hz
  have hz1 : ∀ x, ‖z x‖ = 1 := by
    intro x
    by_cases hx : x = i0
    · subst hx; rw [hz, Function.update_self]; simp
    · rw [hz, Function.update_of_ne hx]; simp
  have h := haar_inv ⟨Matrix.diagonal z, diag_mem z hz1⟩
    (fun ψ : ι → ℂ => ((ψ i0 * (starRingEnd ℂ) (ψ j0)).re) ^ 2)
  simp only [Matrix.mulVec_diagonal] at h
  have zi : z i0 = Complex.I := by rw [hz, Function.update_self]
  have zj : z j0 = 1 := by rw [hz, Function.update_of_ne (Ne.symm hij)]
  simp only [zi, zj, one_mul] at h
  rw [h]
  congr 1
  funext U
  rw [mul_assoc, Complex.I_mul_re, neg_sq]

lemma rot (i0 j0 : ι) (hij : i0 ≠ j0) : m4 i0 = 2 * m22 i0 j0 := by
  have h := haar_inv ⟨houseM i0 j0, houseM_mem i0 j0 hij⟩
    (fun ψ : ι → ℂ => Complex.normSq (ψ i0) ^ 2)
  simp only [houseM_mulVec i0 j0 hij, normSq_lin] at h
  set α : ℝ := -(3 / 5) with hα
  set β : ℝ := -(4 / 5) with hβ
  have hcR : Continuous (fun U : Matrix.unitaryGroup ι ℂ =>
      (L39.col U i0 * (starRingEnd ℂ) (L39.col U j0)).re) :=
    Complex.continuous_re.comp ((cont_colI i0).mul (Complex.continuous_conj.comp (cont_colI j0)))
  have hcI : Continuous (fun U : Matrix.unitaryGroup ι ℂ =>
      (L39.col U i0 * (starRingEnd ℂ) (L39.col U j0)).im) :=
    Complex.continuous_im.comp ((cont_colI i0).mul (Complex.continuous_conj.comp (cont_colI j0)))
  -- pointwise expansion
  have e : ∀ U : Matrix.unitaryGroup ι ℂ,
      (α ^ 2 * Complex.normSq (L39.col U i0) + β ^ 2 * Complex.normSq (L39.col U j0) +
        2 * (α * β) * (L39.col U i0 * (starRingEnd ℂ) (L39.col U j0)).re) ^ 2 =
      (α ^ 4 * Complex.normSq (L39.col U i0) ^ 2 + β ^ 4 * Complex.normSq (L39.col U j0) ^ 2 +
        2 * α ^ 2 * β ^ 2 * (Complex.normSq (L39.col U i0) * Complex.normSq (L39.col U j0))) +
      4 * (α * β) * ((α ^ 2 * Complex.normSq (L39.col U i0) + β ^ 2 * Complex.normSq (L39.col U j0)) *
        (L39.col U i0 * (starRingEnd ℂ) (L39.col U j0)).re) +
      4 * α ^ 2 * β ^ 2 * ((L39.col U i0 * (starRingEnd ℂ) (L39.col U j0)).re) ^ 2 := by
    intro U; ring
  simp only [e] at h
  have i1 : Integrable (fun U : Matrix.unitaryGroup ι ℂ =>
      α ^ 4 * Complex.normSq (L39.col U i0) ^ 2 + β ^ 4 * Complex.normSq (L39.col U j0) ^ 2 +
        2 * α ^ 2 * β ^ 2 * (Complex.normSq (L39.col U i0) * Complex.normSq (L39.col U j0))) (haarU ι) :=
    integrable_cont _ (by
      have := cont_N (ι := ι) i0
      have := cont_N (ι := ι) j0
      fun_prop)
  have i2 : Integrable (fun U : Matrix.unitaryGroup ι ℂ =>
      4 * (α * β) * ((α ^ 2 * Complex.normSq (L39.col U i0) + β ^ 2 * Complex.normSq (L39.col U j0)) *
        (L39.col U i0 * (starRingEnd ℂ) (L39.col U j0)).re)) (haarU ι) :=
    integrable_cont _ (by
      have := cont_N (ι := ι) i0
      have := cont_N (ι := ι) j0
      fun_prop)
  have i3 : Integrable (fun U : Matrix.unitaryGroup ι ℂ =>
      4 * α ^ 2 * β ^ 2 * ((L39.col U i0 * (starRingEnd ℂ) (L39.col U j0)).re) ^ 2) (haarU ι) :=
    integrable_cont _ (by fun_prop)
  have i12 : Integrable (fun U : Matrix.unitaryGroup ι ℂ =>
      (α ^ 4 * Complex.normSq (L39.col U i0) ^ 2 + β ^ 4 * Complex.normSq (L39.col U j0) ^ 2 +
        2 * α ^ 2 * β ^ 2 * (Complex.normSq (L39.col U i0) * Complex.normSq (L39.col U j0))) +
      4 * (α * β) * ((α ^ 2 * Complex.normSq (L39.col U i0) + β ^ 2 * Complex.normSq (L39.col U j0)) *
        (L39.col U i0 * (starRingEnd ℂ) (L39.col U j0)).re)) (haarU ι) := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    phase_neg i0 j0 hij] at h
  have iA : Integrable (fun U : Matrix.unitaryGroup ι ℂ =>
      α ^ 4 * Complex.normSq (L39.col U i0) ^ 2) (haarU ι) :=
    integrable_cont _ (by have := cont_N (ι := ι) i0; fun_prop)
  have iB : Integrable (fun U : Matrix.unitaryGroup ι ℂ =>
      β ^ 4 * Complex.normSq (L39.col U j0) ^ 2) (haarU ι) :=
    integrable_cont _ (by have := cont_N (ι := ι) j0; fun_prop)
  have iC : Integrable (fun U : Matrix.unitaryGroup ι ℂ =>
      2 * α ^ 2 * β ^ 2 * (Complex.normSq (L39.col U i0) * Complex.normSq (L39.col U j0))) (haarU ι) :=
    integrable_cont _ (by
      have := cont_N (ι := ι) i0
      have := cont_N (ι := ι) j0
      fun_prop)
  have iAB : Integrable (fun U : Matrix.unitaryGroup ι ℂ =>
      α ^ 4 * Complex.normSq (L39.col U i0) ^ 2 + β ^ 4 * Complex.normSq (L39.col U j0) ^ 2) (haarU ι) :=
    iA.add iB
  rw [integral_add iAB iC, integral_add iA iB, integral_const_mul, integral_const_mul,
    integral_const_mul] at h
  -- ∫ R² = m22 / 2
  have hR : ∫ U, ((L39.col U i0 * (starRingEnd ℂ) (L39.col U j0)).re) ^ 2 ∂(haarU ι) =
      m22 i0 j0 / 2 := by
    have hsum : ∀ U : Matrix.unitaryGroup ι ℂ,
        ((L39.col U i0 * (starRingEnd ℂ) (L39.col U j0)).re) ^ 2 +
          ((L39.col U i0 * (starRingEnd ℂ) (L39.col U j0)).im) ^ 2 =
        Complex.normSq (L39.col U i0) * Complex.normSq (L39.col U j0) := by
      intro U
      rw [← Complex.normSq_conj (L39.col U j0), ← Complex.normSq_mul, Complex.normSq_apply]
      ring
    have h2 : ∫ U, ((L39.col U i0 * (starRingEnd ℂ) (L39.col U j0)).re) ^ 2 ∂(haarU ι) +
        ∫ U, ((L39.col U i0 * (starRingEnd ℂ) (L39.col U j0)).im) ^ 2 ∂(haarU ι) = m22 i0 j0 := by
      rw [← integral_add (integrable_cont _ (by fun_prop)) (integrable_cont _ (by fun_prop))]
      unfold m22
      congr 1
      funext U
      exact hsum U
    rw [← phase_I i0 j0 hij] at h2
    linarith
  rw [hR, mul_zero, add_zero] at h
  have hm : m4 j0 = m4 i0 := m4_perm j0 i0
  unfold m4 at hm
  unfold m22 at h hR
  unfold m4 m22
  rw [hm] at h
  rw [hα, hβ] at h
  nlinarith [h]

lemma moment4 (hn : 2 ≤ Fintype.card ι) :
    ∑ i : ι, m4 i = 2 / ((Fintype.card ι : ℝ) + 1) := by
  obtain ⟨i0, j0, hij⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  set M4 := m4 i0 with hM4
  set M22 := m22 i0 j0 with hM22
  have hrot : M4 = 2 * M22 := rot i0 j0 hij
  have hrow : ∀ i : ι, ∑ j : ι, m22 i j = M4 + ((Fintype.card ι : ℝ) - 1) * M22 := by
    intro i
    have e : ∀ j : ι, m22 i j = if j = i then M4 else M22 := by
      intro j
      split_ifs with h
      · subst h
        rw [hM4, ← m4_perm j i0]
        unfold m4 m22
        congr 1
        funext U
        ring
      · exact m22_perm i j i0 j0 (Ne.symm h) hij
    simp only [e]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_eq', if_pos (Finset.mem_univ _),
      Finset.card_singleton, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    have : 1 ≤ Fintype.card ι := by omega
    push_cast [this]
    ring
  have hs := sum_moments (ι := ι)
  simp only [hrow] at hs
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hm : ∀ i : ι, m4 i = M4 := fun i => m4_perm i i0
  simp only [hm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  rw [hrot] at hs ⊢
  field_simp
  nlinarith [hs]

lemma rhoH_diag_real (t : ℕ) (a : Fin t → ι) :
    rhoHaar ι t a a = ((∫ U, ∏ j, Complex.normSq (L39.col U (a j)) ∂(haarU ι) : ℝ) : ℂ) := by
  rw [rhoHaar_entry, ← integral_complex_ofReal]
  congr 1
  funext U
  unfold proj tensorPow
  rw [Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj, map_prod]

lemma pH_bound (t : ℕ) :
    ∑ a : Fin t → ι, (if Function.Injective a then 0 else (rhoHaar ι t a a).re) ≤
      ((t : ℝ) * ((t : ℝ) - 1) / 2) * ∑ i : ι, m4 i := by
  have hint : ∀ a : Fin t → ι, Integrable (fun U : Matrix.unitaryGroup ι ℂ =>
      ∏ j, Complex.normSq (L39.col U (a j))) (haarU ι) :=
    fun a => integrable_cont _ (continuous_finsetProd _ (fun j _ => cont_N (a j)))
  have e1 : ∀ a : Fin t → ι, (if Function.Injective a then 0 else (rhoHaar ι t a a).re) =
      ∫ U, (if Function.Injective a then 0 else ∏ j, Complex.normSq (L39.col U (a j))) ∂(haarU ι) := by
    intro a
    split_ifs
    · simp
    · rw [rhoH_diag_real, Complex.ofReal_re]
  simp only [e1]
  rw [← integral_finsetSum _ (fun a _ => by
    split_ifs
    · exact integrable_zero _ _ _
    · exact hint a)]
  have hint4 : ∀ i : ι, Integrable (fun U : Matrix.unitaryGroup ι ℂ =>
      Complex.normSq (L39.col U i) ^ 2) (haarU ι) :=
    fun i => integrable_cont _ ((cont_N i).pow 2)
  have : ((t : ℝ) * ((t : ℝ) - 1) / 2) * ∑ i : ι, m4 i =
      ∫ U, ((t : ℝ) * ((t : ℝ) - 1) / 2) * ∑ i : ι, Complex.normSq (L39.col U i) ^ 2 ∂(haarU ι) := by
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => hint4 i)]
    rfl
  rw [this]
  apply integral_mono
  · exact integrable_finsetSum _ (fun a _ => by
      split_ifs
      · exact integrable_zero _ _ _
      · exact hint a)
  · exact (integrable_finsetSum _ (fun i _ => hint4 i)).const_mul _
  · intro U
    exact noninj_le t (fun i => Complex.normSq (L39.col U i)) (fun i => Complex.normSq_nonneg _)
      (sumN U)

lemma rhoHaar_psd (t : ℕ) : (rhoHaar ι t).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (rhoHaar_herm t) (fun x => ?_)
  have h1 : star x ⬝ᵥ (rhoHaar ι t *ᵥ x) = (proj x * rhoHaar ι t).trace := by
    rw [Matrix.trace_mul_comm, trace_mul_proj]
  rw [h1, trace_M_rhoHaar]
  have e : ∀ U : Matrix.unitaryGroup ι ℂ, star (tensorPow (L39.col U) t) ⬝ᵥ
      (proj x *ᵥ tensorPow (L39.col U) t) =
      ((Complex.normSq (star x ⬝ᵥ tensorPow (L39.col U) t) : ℝ) : ℂ) := by
    intro U
    unfold proj
    rw [vmv_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.star_dotProduct (v := tensorPow (L39.col U) t) (w := x), Complex.star_def,
      Complex.mul_conj]
  simp only [e]
  rw [integral_complex_ofReal]
  exact Complex.zero_le_real.mpr (integral_nonneg (fun U => Complex.normSq_nonneg _))

end Moments

lemma rho_psd {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (V : Submodule (ZMod q) (ι → ZMod q)) (t : ℕ) : (rho V t).PosSemidef := by
  classical
  unfold rho
  apply Matrix.PosSemidef.smul
  · exact Matrix.posSemidef_sum _ (fun v _ => Matrix.posSemidef_vecMulVec_self_star _)
  · have : ((Nat.card V : ℂ))⁻¹ = (((Nat.card V : ℝ))⁻¹ : ℝ) := by push_cast; rfl
    rw [this]
    exact Complex.zero_le_real.mpr (by positivity)

end L37

namespace L37

open TNTool L39 L33 L323 QAdvFew.PoQOracle.Supplement

lemma traceNorm_smul_real {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ)
    (hA : A.IsHermitian) (c : ℝ) : traceNorm ((c : ℂ) • A) = |c| * traceNorm A := by
  set U : Matrix κ κ ℂ := (hA.eigenvectorUnitary : Matrix κ κ ℂ) with hU
  have hUU' : star U * U = 1 := Unitary.star_mul_self_of_mem (hA.eigenvectorUnitary).2
  have hAd : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hcA : (c : ℂ) • A = U * Matrix.diagonal (fun i => ((c * hA.eigenvalues i : ℝ) : ℂ)) * star U := by
    have hdiag : Matrix.diagonal (fun i => ((c * hA.eigenvalues i : ℝ) : ℂ)) =
        (c : ℂ) • Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
    conv_lhs => rw [hAd]
  have hD : (Matrix.diagonal (fun i => ((c * hA.eigenvalues i : ℝ) : ℂ))).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  have hW : Uᴴ * U = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hUU'
  rw [hcA, Matrix.star_eq_conjTranspose, traceNorm_conj_isometry U hW _ hD, traceNorm_diag_real,
    traceNorm_eq_sum_abs A hA, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [abs_mul]

lemma rhoA_entry {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime] (t : ℕ)
    (a b : Fin t → ι) :
    rho (⊤ : Submodule (ZMod q) (ι → ZMod q)) t a b = ((Fintype.card ι : ℂ) ^ t)⁻¹ *
      (if (errVec a : ι → ZMod q) = errVec b then 1 else 0) := by
  rw [rho_entry ⊤ (Fintype.card ι) (Mtop ι q) (Mtop_gen ι q) t a b]
  congr 1
  by_cases h : (errVec a : ι → ZMod q) = errVec b
  · rw [if_pos ((Mtop_mulVec ι q _ _).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((Mtop_mulVec ι q _ _).mp h')), if_neg h]

lemma range_iff_image {ι : Type} [DecidableEq ι] {t : ℕ} (a b : Fin t → ι) :
    Set.range a = Set.range b ↔ Finset.univ.image a = Finset.univ.image b := by
  rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Set.image_univ]

lemma cnt_ne_of_range {ι : Type} [DecidableEq ι] {t : ℕ} (a b : Fin t → ι)
    (ha : Function.Injective a) (hb : Function.Injective b) (h : Set.range a ≠ Set.range b) :
    ∃ i, cnt a i ≠ cnt b i := by
  by_contra hc
  push Not at hc
  apply h
  ext i
  have := hc i
  rw [cnt_inj a ha, cnt_inj b hb] at this
  constructor
  · intro hi
    rw [if_pos hi] at this
    by_contra hi'
    rw [if_neg hi'] at this
    exact one_ne_zero this
  · intro hi
    rw [if_pos hi] at this
    by_contra hi'
    rw [if_neg hi'] at this
    exact zero_ne_one this

lemma cnt_ne_of_noninj {ι : Type} [DecidableEq ι] {t : ℕ} (a b : Fin t → ι)
    (ha : Function.Injective a) (hb : ¬ Function.Injective b) : ∃ i, cnt a i ≠ cnt b i := by
  obtain ⟨x, y, hxy, hne⟩ : ∃ x y, b x = b y ∧ x ≠ y := by
    by_contra hc
    push Not at hc
    exact hb (fun x y h => hc x y h)
  refine ⟨b x, ?_⟩
  have h1 : cnt a (b x) ≤ 1 := by
    rw [cnt_inj a ha]; split_ifs <;> omega
  have h2 : 2 ≤ cnt b (b x) := by
    unfold cnt
    have hsub : ({x, y} : Finset (Fin t)) ⊆ Finset.univ.filter (fun j => b j = b x) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hj with rfl | rfl
      · rfl
      · exact hxy.symm
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at this
    exact this
  omega

/-- The block matrix `A = ∑ |a⟩⟨b|` over collision-free tuples with equal ranges. -/
noncomputable def Ablk {ι : Type} [DecidableEq ι] (t : ℕ) :
    Matrix {a : Fin t → ι // Function.Injective a} {a : Fin t → ι // Function.Injective a} ℂ :=
  fun a b => if Finset.univ.image a.1 = Finset.univ.image b.1 then 1 else 0

lemma Ablk_psd {ι : Type} [Fintype ι] [DecidableEq ι] (t : ℕ) : (Ablk (ι := ι) t).PosSemidef := by
  classical
  have e : Ablk (ι := ι) t = ∑ S : Finset ι, Matrix.vecMulVec
      (fun a : {a : Fin t → ι // Function.Injective a} => if Finset.univ.image a.1 = S then (1 : ℂ) else 0)
      (star (fun a : {a : Fin t → ι // Function.Injective a} =>
        if Finset.univ.image a.1 = S then (1 : ℂ) else 0)) := by
    ext a b
    rw [Matrix.sum_apply]
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, Ablk]
    rw [Finset.sum_eq_single (Finset.univ.image a.1)]
    · by_cases h : Finset.univ.image a.1 = Finset.univ.image b.1
      · rw [if_pos h, if_pos rfl, if_pos h.symm]; simp
      · rw [if_neg h, if_neg (Ne.symm h)]; simp
    · intro S _ hS
      rw [if_neg (Ne.symm hS)]
      simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [e]
  exact Matrix.posSemidef_sum _ (fun S _ => Matrix.posSemidef_vecMulVec_self_star _)

lemma traceNorm_Ablk {ι : Type} [Fintype ι] [DecidableEq ι] (t : ℕ) :
    traceNorm (Ablk (ι := ι) t) = Fintype.card {a : Fin t → ι // Function.Injective a} := by
  rw [traceNorm_psd _ (Ablk_psd t)]
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Ablk]
  simp

end L37

open TNTool L39 L33 L323 L37 QAdvFew.PoQOracle.Supplement in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : ℕ} [Fact q.Prime]
    (t : ℕ) :
    traceNorm (rho (⊤ : Submodule (ZMod q) (ι → ZMod q)) t - rhoHaar ι t) / 2 ≤
      (t : ℝ) * ((t : ℝ) - 1) / (Fintype.card ι : ℝ) := by
  classical
  set n := Fintype.card ι with hndef
  have hn : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  have hA := rho_psd (⊤ : Submodule (ZMod q) (ι → ZMod q)) t
  have hH := rhoHaar_psd (ι := ι) t
  have htrA : (rho (⊤ : Submodule (ZMod q) (ι → ZMod q)) t).trace = 1 := trace_rhoC ⊤ t
  have htrH : (rhoHaar ι t).trace = 1 := trace_rhoHaar t
  have htt : (0 : ℝ) ≤ (t : ℝ) * ((t : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp
    · have : (1 : ℝ) ≤ t := by exact_mod_cast h
      nlinarith
  have hle2 : traceNorm (rho (⊤ : Submodule (ZMod q) (ι → ZMod q)) t - rhoHaar ι t) ≤ 2 := by
    have := traceNorm_sub_le _ _ hA hH
    rw [htrA, htrH] at this
    norm_num at this
    linarith
  by_cases hbig : (n : ℝ) ≤ (t : ℝ) * ((t : ℝ) - 1)
  · have : (1 : ℝ) ≤ (t : ℝ) * ((t : ℝ) - 1) / n := by rw [le_div_iff₀ hn]; linarith
    linarith
  push Not at hbig
  have htn : t ≤ n := by
    rcases Nat.lt_or_ge t 2 with h | h
    · have : 1 ≤ n := Fintype.card_pos
      omega
    · have h2 : (t : ℝ) ≤ (t : ℝ) * ((t : ℝ) - 1) := by
        have : (2 : ℝ) ≤ t := by exact_mod_cast h
        nlinarith
      have : (t : ℝ) < n := lt_of_le_of_lt h2 hbig
      exact_mod_cast this.le
  obtain ⟨emb⟩ : Nonempty (Fin t ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact htn)
  set a0 : Fin t → ι := ⇑emb with ha0def
  have ha0 : Function.Injective a0 := emb.injective
  set g : ℝ := (rhoHaar ι t a0 a0).re with hg
  have hgc : ∀ a : Fin t → ι, Function.Injective a → rhoHaar ι t a a = (g : ℂ) := by
    intro a ha
    rw [rhoH_diag_const t a a0 ha ha0, hg, rhoH_diag_real, Complex.ofReal_re]
  set c : ℝ := ((n : ℝ) ^ t)⁻¹ - g with hc
  set D := rho (⊤ : Submodule (ZMod q) (ι → ZMod q)) t - rhoHaar ι t with hDdef
  have hD : D.IsHermitian := hA.1.sub hH.1
  have hblk : ∀ x y : Fin t → ι, Function.Injective x → ¬ Function.Injective y → D x y = 0 := by
    intro x y hx hy
    rw [hDdef, Matrix.sub_apply, rhoA_entry]
    have h1 : ¬ (errVec x : ι → ZMod q) = errVec y := by
      intro h
      exact hy ((errVec_eq_iff x y hx).mp h.symm).1
    rw [if_neg h1, mul_zero, zero_sub, neg_eq_zero]
    obtain ⟨i, hi⟩ := cnt_ne_of_noninj x y hx hy
    exact rhoH_cnt t x y i hi
  rw [traceNorm_two_block D hD (fun a => Function.Injective a) hblk]
  have hP : D.submatrix (Subtype.val : {a : Fin t → ι // Function.Injective a} → _) Subtype.val =
      (c : ℂ) • Ablk t := by
    ext a b
    rw [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, hDdef, Matrix.sub_apply, rhoA_entry]
    simp only [Ablk]
    by_cases hr : Set.range a.1 = Set.range b.1
    · have h1 : (errVec a.1 : ι → ZMod q) = errVec b.1 :=
        (errVec_eq_iff b.1 a.1 b.2).mpr ⟨a.2, hr⟩
      rw [if_pos h1, if_pos ((range_iff_image a.1 b.1).mp hr), rhoH_same_range t a.1 b.1 a.2 b.2 hr,
        hgc a.1 a.2, hc]
      push_cast
      ring
    · have h1 : ¬ (errVec a.1 : ι → ZMod q) = errVec b.1 := by
        intro h
        exact hr ((errVec_eq_iff b.1 a.1 b.2).mp h).2
      obtain ⟨i, hi⟩ := cnt_ne_of_range a.1 b.1 a.2 b.2 hr
      rw [if_neg h1, if_neg (fun h => hr ((range_iff_image a.1 b.1).mpr h)),
        rhoH_cnt t a.1 b.1 i hi]
      simp
  rw [hP, traceNorm_smul_real _ (Ablk_psd t).1, traceNorm_Ablk]
  have hN : D.submatrix (Subtype.val : {a : Fin t → ι // ¬ Function.Injective a} → (Fin t → ι)) (Subtype.val : {a : Fin t → ι // ¬ Function.Injective a} → (Fin t → ι)) =
      (rho (⊤ : Submodule (ZMod q) (ι → ZMod q)) t).submatrix (Subtype.val : {a : Fin t → ι // ¬ Function.Injective a} → (Fin t → ι)) (Subtype.val : {a : Fin t → ι // ¬ Function.Injective a} → (Fin t → ι)) -
        (rhoHaar ι t).submatrix (Subtype.val : {a : Fin t → ι // ¬ Function.Injective a} → (Fin t → ι)) (Subtype.val : {a : Fin t → ι // ¬ Function.Injective a} → (Fin t → ι)) := by
    ext a b
    rfl
  rw [hN]
  have hNle := traceNorm_sub_le _ _ (hA.submatrix (Subtype.val : {a : Fin t → ι // ¬ Function.Injective a} → (Fin t → ι))) (hH.submatrix (Subtype.val : {a : Fin t → ι // ¬ Function.Injective a} → (Fin t → ι)))
  -- subtype sums as indicator sums
  have hsubsum : ∀ f : (Fin t → ι) → ℝ,
      ∑ a : {a : Fin t → ι // ¬ Function.Injective a}, f a.1 =
        ∑ a : Fin t → ι, (if Function.Injective a then 0 else f a) := by
    intro f
    rw [← Finset.sum_subtype (Finset.univ.filter fun a : Fin t → ι => ¬ Function.Injective a)
      (fun a => by simp) f, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h : Function.Injective a <;> simp [h]
  have htrAN : ((rho (⊤ : Submodule (ZMod q) (ι → ZMod q)) t).submatrix
      (Subtype.val : {a : Fin t → ι // ¬ Function.Injective a} → (Fin t → ι)) (Subtype.val : {a : Fin t → ι // ¬ Function.Injective a} → (Fin t → ι))).trace.re =
      ∑ a : Fin t → ι, (if Function.Injective a then 0 else ((n : ℝ) ^ t)⁻¹) := by
    unfold Matrix.trace
    rw [Complex.re_sum]
    have e : ∀ a : {a : Fin t → ι // ¬ Function.Injective a},
        (((rho (⊤ : Submodule (ZMod q) (ι → ZMod q)) t).submatrix (Subtype.val : {a : Fin t → ι // ¬ Function.Injective a} → (Fin t → ι)) (Subtype.val : {a : Fin t → ι // ¬ Function.Injective a} → (Fin t → ι))).diag a).re =
        ((n : ℝ) ^ t)⁻¹ := by
      intro a
      rw [Matrix.diag_apply, Matrix.submatrix_apply, rhoA_entry, if_pos rfl, mul_one]
      push_cast
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.ofReal_re]
    simp only [e]
    exact hsubsum (fun _ => ((n : ℝ) ^ t)⁻¹)
  have htrHN : ((rhoHaar ι t).submatrix
      (Subtype.val : {a : Fin t → ι // ¬ Function.Injective a} → (Fin t → ι)) (Subtype.val : {a : Fin t → ι // ¬ Function.Injective a} → (Fin t → ι))).trace.re =
      ∑ a : Fin t → ι, (if Function.Injective a then 0 else (rhoHaar ι t a a).re) := by
    unfold Matrix.trace
    rw [Complex.re_sum]
    exact hsubsum (fun a => (rhoHaar ι t a a).re)
  rw [htrAN, htrHN] at hNle
  set qA := ∑ a : Fin t → ι, (if Function.Injective a then 0 else ((n : ℝ) ^ t)⁻¹) with hqA
  set qH := ∑ a : Fin t → ι, (if Function.Injective a then 0 else (rhoHaar ι t a a).re) with hqH
  set NP := (Fintype.card {a : Fin t → ι // Function.Injective a} : ℝ) with hNP
  have hNPsum : ∀ x : ℝ, ∑ a : Fin t → ι, (if Function.Injective a then x else 0) = NP * x := by
    intro x
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hNP,
      Fintype.card_subtype]
  have hsplit : ∀ f : (Fin t → ι) → ℝ, ∑ a, f a =
      ∑ a : Fin t → ι, (if Function.Injective a then f a else 0) +
        ∑ a : Fin t → ι, (if Function.Injective a then 0 else f a) := by
    intro f
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    split_ifs <;> ring
  have i1 : NP * ((n : ℝ) ^ t)⁻¹ + qA = 1 := by
    have h := hsplit (fun _ => ((n : ℝ) ^ t)⁻¹)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      hNPsum] at h
    rw [← h]
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero _ hn.ne')
  have i2 : NP * g + qH = 1 := by
    have h := hsplit (fun a => (rhoHaar ι t a a).re)
    have h1 : ∑ a : Fin t → ι, (rhoHaar ι t a a).re = 1 := by
      have := congrArg Complex.re htrH
      unfold Matrix.trace at this
      rw [Complex.re_sum] at this
      simpa using this
    have h2 : ∑ a : Fin t → ι, (if Function.Injective a then (rhoHaar ι t a a).re else 0) = NP * g := by
      rw [← hNPsum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      split_ifs with ha
      · rw [hgc a ha, Complex.ofReal_re]
      · rfl
    rw [h1, h2] at h
    linarith
  -- bounds
  have hqAb : qA ≤ (t : ℝ) * ((t : ℝ) - 1) / (2 * n) := by
    have h := noninj_le t (fun _ : ι => (1 / (n : ℝ))) (fun _ => by positivity)
      (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hndef]
        field_simp)
    have e1 : qA = ∑ a : Fin t → ι, (if Function.Injective a then 0 else
        ∏ j, (fun _ : ι => (1 / (n : ℝ))) (a j)) := by
      rw [hqA]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      split_ifs
      · rfl
      · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, inv_pow]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [e1]
    calc _ ≤ _ := h
      _ = (t : ℝ) * ((t : ℝ) - 1) / (2 * n) := by
        rw [← hndef]
        have hn0 : (n : ℝ) ≠ 0 := hn.ne'
        field_simp
  have hqHb : qH ≤ (t : ℝ) * ((t : ℝ) - 1) / n := by
    have h := pH_bound (ι := ι) t
    rcases Nat.lt_or_ge t 2 with ht | ht
    · have : (t : ℝ) * ((t : ℝ) - 1) = 0 := by
        rcases (show t = 0 ∨ t = 1 by omega) with h0 | h0 <;> rw [h0] <;> norm_num
      rw [this, zero_div, zero_mul] at h
      rw [this, zero_div]
      exact h
    · have hn2 : 2 ≤ Fintype.card ι := le_trans ht htn
      rw [moment4 hn2] at h
      calc qH ≤ _ := h
        _ ≤ (t : ℝ) * ((t : ℝ) - 1) / n := by
          rw [← hndef]
          have : (t : ℝ) * ((t : ℝ) - 1) / 2 * (2 / ((n : ℝ) + 1)) = (t : ℝ) * ((t : ℝ) - 1) / ((n : ℝ) + 1) := by
            field_simp
          rw [this]
          apply div_le_div_of_nonneg_left htt hn (by linarith)
  have hcNP : |c| * NP = |qH - qA| := by
    have : c * NP = qH - qA := by
      rw [hc]
      linarith [i1, i2]
    rw [← this, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ NP)]
  rw [hcNP]
  have hfin : |qH - qA| + (qA + qH) ≤ 2 * ((t : ℝ) * ((t : ℝ) - 1) / n) := by
    have hqA' : qA ≤ (t : ℝ) * ((t : ℝ) - 1) / n := by
      calc qA ≤ (t : ℝ) * ((t : ℝ) - 1) / (2 * n) := hqAb
        _ ≤ (t : ℝ) * ((t : ℝ) - 1) / n := div_le_div_of_nonneg_left htt hn (by linarith)
    rcases le_total qA qH with h | h
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  linarith
