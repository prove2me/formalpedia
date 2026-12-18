-- Prove2me | solution 1 for NoLowDegTest.lemma_3_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:02:33.714531+00:00
-- url     : https://prove2.me/submissions/6688d995-10fa-4ddd-9063-cc242d62dbb3

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_66.hex_1e.Def_NoLowDegTest_Haar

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

open TNTool L39 in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (t : ℕ) (γ ε : ℝ)
    (hγ : traceNorm (rho C t - rhoHaar ι t) / 2 ≤ γ) (hη : eta ι ε (PC C) < 1 / 2 - 3 * γ / 2) :
    ∀ (k : ℕ) (M : Matrix (Fin k → ι) (Fin k → ι) ℂ), IsTester (PC C) ε k M → t + 1 ≤ k := by
  intro k M hM
  by_contra hkt
  push Not at hkt
  obtain ⟨s, rfl⟩ : ∃ s, t = k + s := ⟨t - k, by omega⟩
  have hD : (rho C (k + s) - rhoHaar ι (k + s)).IsHermitian :=
    (rhoC_herm C (k + s)).sub (rhoHaar_herm (k + s))
  have htr : (rho C (k + s) - rhoHaar ι (k + s)).trace = 0 := by
    rw [Matrix.trace_sub, trace_rhoC, trace_rhoHaar, sub_self]
  have hvar := trace_mul_le_half (Mext k s M) (rho C (k + s) - rhoHaar ι (k + s))
    (Mext_psd k s M hM.1) (one_sub_Mext_psd k s M hM.2.1) hD htr
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hvar
  have h0 := accept_rhoC C ε k s M hM
  have h1 : (Mext k s M * rhoHaar ι (k + s)).trace.re ≤ 1 / 3 + 2 / 3 * eta ι ε (PC C) := by
    rw [trace_M_rhoHaar]
    have e : ∀ U : Matrix.unitaryGroup ι ℂ, star (tensorPow (col U) (k + s)) ⬝ᵥ
        (Mext k s M *ᵥ tensorPow (col U) (k + s)) =
        star (tensorPow (col U) k) ⬝ᵥ (M *ᵥ tensorPow (col U) k) :=
      fun U => Mext_form k s M _ (col_unit U)
    simp only [e]
    exact haar_accept_le C ε k M hM
  linarith
