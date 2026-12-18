-- Prove2me | solution 1 for RenyiGapFreeGirth.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:53:23.195039+00:00
-- url     : https://prove2.me/submissions/6e1d1269-151a-4165-a3c9-30dae203fd38

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_fb.hex_02.Def_RenyiGapFreeGirth_FreeModel

open Matrix
open scoped ComplexOrder

open RenyiGapFreeGirth

namespace L44

section TN
variable {m : Type*} [Fintype m] [DecidableEq m]

lemma trace_mul_psd_nonneg {N X : Matrix m m ℂ} (hN : N.PosSemidef) (hX : X.PosSemidef) :
    0 ≤ (N * X).trace := by
  obtain ⟨k, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  rw [hv, Finset.mul_sum, trace_sum]
  refine Finset.sum_nonneg (fun j _ => ?_)
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  exact hN.dotProduct_mulVec_nonneg (v j)

/-- For Hermitian `X`, the eigenvalues of `Xᴴ X` are the squares of those of `X`. -/
lemma sqSing_multiset {X : Matrix m m ℂ} (hX : X.IsHermitian) :
    Multiset.map (sqSing X) Finset.univ.val =
      Multiset.map (fun i => hX.eigenvalues i ^ 2) Finset.univ.val := by
  set hP := isHermitian_conjTranspose_mul_self X
  have h1 := hP.charpoly_eq
  set U : Matrix m m ℂ := (hX.eigenvectorUnitary : Matrix m m ℂ) with hUdef
  have hspec : X = U * diagonal (RCLike.ofReal ∘ hX.eigenvalues) * star U := by
    have := hX.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hXX : Xᴴ * X = U * (diagonal (RCLike.ofReal ∘ hX.eigenvalues) *
      diagonal (RCLike.ofReal ∘ hX.eigenvalues)) * star U := by
    rw [hX.eq]
    conv_lhs => rw [hspec]
    calc U * diagonal (RCLike.ofReal ∘ hX.eigenvalues) * star U *
          (U * diagonal (RCLike.ofReal ∘ hX.eigenvalues) * star U)
        = U * diagonal (RCLike.ofReal ∘ hX.eigenvalues) * (star U * U) *
            diagonal (RCLike.ofReal ∘ hX.eigenvalues) * star U := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h2 : (Xᴴ * X).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (((hX.eigenvalues i ^ 2 : ℝ)) : ℂ)) := by
    rw [hXX, charpoly_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, diagonal_mul_diagonal,
      charpoly_diagonal]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp [sq]
  have h3 : Multiset.map (fun i => ((sqSing X i : ℝ) : ℂ)) Finset.univ.val =
      Multiset.map (fun i => ((hX.eigenvalues i ^ 2 : ℝ) : ℂ)) Finset.univ.val := by
    have e1 := Polynomial.roots_multiset_prod_X_sub_C
      (Multiset.map (fun i => ((sqSing X i : ℝ) : ℂ)) Finset.univ.val)
    have e2 := Polynomial.roots_multiset_prod_X_sub_C
      (Multiset.map (fun i => ((hX.eigenvalues i ^ 2 : ℝ) : ℂ)) Finset.univ.val)
    rw [← e1, ← e2]
    congr 1
    simp only [Multiset.map_map, Function.comp_def]
    have k1 : (Multiset.map (fun i => Polynomial.X - Polynomial.C ((sqSing X i : ℝ) : ℂ))
        Finset.univ.val).prod = (Xᴴ * X).charpoly := by
      rw [h1]; rfl
    have k2 : (Multiset.map (fun i => Polynomial.X - Polynomial.C ((hX.eigenvalues i ^ 2 : ℝ) : ℂ))
        Finset.univ.val).prod = (Xᴴ * X).charpoly := by
      rw [h2]; rfl
    rw [k1, k2]
  have h4 := congrArg (Multiset.map Complex.re) h3
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at h4
  exact h4

lemma traceNorm_herm {X : Matrix m m ℂ} (hX : X.IsHermitian) :
    traceNorm X = ∑ i, |hX.eigenvalues i| := by
  unfold traceNorm
  have h := congrArg (fun s => (s.map Real.sqrt).sum) (sqSing_multiset hX)
  simp only [Multiset.map_map, Function.comp_def] at h
  have e1 : ∑ j, Real.sqrt (sqSing X j) = (Multiset.map (fun j => Real.sqrt (sqSing X j))
      Finset.univ.val).sum := rfl
  have e2 : ∑ i, |hX.eigenvalues i| = (Multiset.map (fun i => Real.sqrt (hX.eigenvalues i ^ 2))
      Finset.univ.val).sum := by
    rw [show ∑ i, |hX.eigenvalues i| = (Multiset.map (fun i => |hX.eigenvalues i|)
      Finset.univ.val).sum from rfl]
    congr 1
    refine Multiset.map_congr rfl (fun i _ => ?_)
    rw [Real.sqrt_sq_eq_abs]
  rw [e1, e2, h]

/-- A sign unitary realizing the trace norm of a Hermitian matrix. -/
lemma exists_sign {X : Matrix m m ℂ} (hX : X.IsHermitian) :
    ∃ U : Matrix m m ℂ, (1 - U).PosSemidef ∧ (∑ i, ∑ j, ‖U i j‖ ^ 2 = Fintype.card m) ∧
      RCLike.re (U * X).trace = traceNorm X := by
  set V : Matrix m m ℂ := (hX.eigenvectorUnitary : Matrix m m ℂ) with hVdef
  have hspec : X = V * diagonal (RCLike.ofReal ∘ hX.eigenvalues) * star V := by
    have := hX.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hVV : star V * V = 1 := Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hVV' : V * star V = 1 := Unitary.coe_mul_star_self hX.eigenvectorUnitary
  set sgn : m → ℝ := fun i => if 0 ≤ hX.eigenvalues i then 1 else -1 with hsgn
  set U : Matrix m m ℂ := V * diagonal (fun i => ((sgn i : ℝ) : ℂ)) * star V with hUdef
  refine ⟨U, ?_, ?_, ?_⟩
  · have h1 : (1 : Matrix m m ℂ) - U = V * diagonal (fun i => ((1 - sgn i : ℝ) : ℂ)) * star V := by
      have : (1 : Matrix m m ℂ) = V * diagonal (fun _ => ((1 : ℝ) : ℂ)) * star V := by
        rw [show diagonal (fun _ => ((1 : ℝ) : ℂ)) = (1 : Matrix m m ℂ) by simp,
          Matrix.mul_one, hVV']
      rw [hUdef]
      conv_lhs => rw [this]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
      congr 3
      funext i; push_cast; ring
    rw [h1, star_eq_conjTranspose]
    apply PosSemidef.mul_mul_conjTranspose_same
    apply PosSemidef.diagonal
    intro i
    have : 0 ≤ 1 - sgn i := by simp only [hsgn]; split_ifs <;> norm_num
    exact Complex.zero_le_real.mpr this
  · have hUU : Uᴴ * U = 1 := by
      have hd : (diagonal (fun i => ((sgn i : ℝ) : ℂ)))ᴴ * diagonal (fun i => ((sgn i : ℝ) : ℂ)) =
          1 := by
        rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
        congr 1; funext i
        simp only [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal, hsgn]
        split_ifs <;> norm_num
      rw [hUdef, conjTranspose_mul, conjTranspose_mul, ← star_eq_conjTranspose (star V),
        star_star, ← star_eq_conjTranspose V]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star V) V, hVV, Matrix.one_mul,
        ← Matrix.mul_assoc (diagonal fun i => ((sgn i : ℝ) : ℂ))ᴴ, hd, Matrix.one_mul, hVV']
    have htr : (Uᴴ * U).trace = ∑ i, ∑ j, ((‖U j i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [trace, diag, mul_apply, conjTranspose_apply]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [RCLike.star_def, Complex.conj_mul']; push_cast; ring
    rw [hUU, trace_one] at htr
    have h2 := congrArg Complex.re htr
    simp only [Complex.natCast_re, Complex.re_sum, Complex.ofReal_re] at h2
    rw [Finset.sum_comm]
    exact h2.symm
  · rw [traceNorm_herm hX]
    have e : U * X = V * (diagonal (fun i => ((sgn i : ℝ) : ℂ)) *
        diagonal (RCLike.ofReal ∘ hX.eigenvalues)) * star V := by
      rw [hUdef]
      conv_lhs => rw [hspec]
      calc V * diagonal (fun i => ((sgn i : ℝ) : ℂ)) * star V *
            (V * diagonal (RCLike.ofReal ∘ hX.eigenvalues) * star V)
          = V * diagonal (fun i => ((sgn i : ℝ) : ℂ)) * (star V * V) *
              diagonal (RCLike.ofReal ∘ hX.eigenvalues) * star V := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hVV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [e, trace_mul_cycle, hVV, Matrix.one_mul, diagonal_mul_diagonal, trace_diagonal,
      RCLike.re_to_complex, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re, hsgn]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring

lemma re_tr_psd_le (U P : Matrix m m ℂ) (hU : (1 - U).PosSemidef) (hP : P.PosSemidef) :
    RCLike.re (U * P).trace ≤ RCLike.re P.trace := by
  have h := trace_mul_psd_nonneg hU hP
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub] at h
  have h' := (Complex.nonneg_iff.mp h).1
  simp only [Complex.sub_re] at h'
  simp only [RCLike.re_to_complex]
  linarith

lemma norm_tr_le (U A : Matrix m m ℂ) (hU : ∑ i, ∑ j, ‖U i j‖ ^ 2 = Fintype.card m) :
    ‖(U * A).trace‖ ≤ Real.sqrt (Fintype.card m) * hsNorm A := by
  have e : (U * A).trace = ∑ p : m × m, U p.1 p.2 * A p.2 p.1 := by
    simp only [trace, diag, mul_apply]
    rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [e]
  calc ‖∑ p : m × m, U p.1 p.2 * A p.2 p.1‖ ≤ ∑ p : m × m, ‖U p.1 p.2‖ * ‖A p.2 p.1‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl (fun p _ => norm_mul _ _)
    _ ≤ Real.sqrt (∑ p : m × m, ‖U p.1 p.2‖ ^ 2) * Real.sqrt (∑ p : m × m, ‖A p.2 p.1‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = Real.sqrt (Fintype.card m) * hsNorm A := by
        congr 1
        · rw [← hU, ← Finset.univ_product_univ, Finset.sum_product]
        · unfold hsNorm
          congr 1
          rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]

end TN

section Z
set_option linter.unusedSectionVars false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma trace_mul_single_mul (A B : Matrix ι ι ℂ) (i j : ι) :
    (A * Matrix.single i j (1 : ℂ) * B).trace = (B * A) j i := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, trace_mul_single]
  simp

lemma toC_apply (M : Matrix ι ι ℝ) (i j : ι) : toC M i j = ((M i j : ℝ) : ℂ) := rfl

lemma toC_mul' (A B : Matrix ι ι ℝ) : toC (A * B) = toC A * toC B :=
  Matrix.map_mul (f := Complex.ofRealHom)

lemma toC_one' : toC (1 : Matrix ι ι ℝ) = 1 :=
  Matrix.map_one _ (by simp) (by simp)

lemma toC_sub' (A B : Matrix ι ι ℝ) : toC (A - B) = toC A - toC B := by
  ext i j; simp [toC]

lemma toC_conjTranspose' (A : Matrix ι ι ℝ) : (toC A)ᴴ = toC Aᵀ := by
  ext i j; simp [toC, conjTranspose_apply, transpose_apply]

/-- `Φ_F(E_ij)` entrywise. -/
lemma chan_single (W : κ → Matrix ι ι ℝ) (F : Matrix ι ι ℝ) (i j : ι) (s t : κ) :
    chanForm W F (Matrix.single i j (1 : ℂ)) s t =
      ((((Fintype.card κ : ℝ))⁻¹ * ((F * (W t)ᵀ * W s * F : Matrix ι ι ℝ) j i) +
        if s = t then ((Fintype.card κ : ℝ))⁻¹ * ((1 - F * F : Matrix ι ι ℝ) j i) else 0 : ℝ) : ℂ) := by
  unfold chanForm
  rw [show toC (W s) * toC F * Matrix.single i j (1 : ℂ) * toC F *
      (toC (W t))ᴴ = (toC (W s) * toC F) * Matrix.single i j (1 : ℂ) * (toC F * (toC (W t))ᴴ) by
    simp only [Matrix.mul_assoc]]
  rw [trace_mul_single_mul, show (1 - toC F * toC F) * Matrix.single i j (1 : ℂ) =
      (1 - toC F * toC F) * Matrix.single i j (1 : ℂ) * 1 by rw [Matrix.mul_one]]
  rw [trace_mul_single_mul, Matrix.one_mul]
  have e1 : toC F * (toC (W t))ᴴ * (toC (W s) * toC F) = toC (F * (W t)ᵀ * W s * F) := by
    rw [toC_conjTranspose', toC_mul', toC_mul', toC_mul']; simp only [Matrix.mul_assoc]
  have e2 : (1 - toC F * toC F) = toC (1 - F * F) := by rw [toC_sub', toC_one', toC_mul']
  rw [e1, e2, toC_apply, toC_apply]
  split_ifs <;> push_cast <;> ring

/-- `Z_F` entrywise, as a double sum. -/
lemma Zout_apply (W : κ → Matrix ι ι ℝ) (F : Matrix ι ι ℝ) (a a' b b' : κ) :
    Zout W F (a, a') (b, b') = ((((Fintype.card ι : ℝ))⁻¹ * ∑ i, ∑ j,
      ((((Fintype.card κ : ℝ))⁻¹ * ((F * (W b)ᵀ * W a * F : Matrix ι ι ℝ) j i) +
        if a = b then ((Fintype.card κ : ℝ))⁻¹ * ((1 - F * F : Matrix ι ι ℝ) j i) else 0) *
      (((Fintype.card κ : ℝ))⁻¹ * ((F * (W b')ᵀ * W a' * F : Matrix ι ι ℝ) j i) +
        if a' = b' then ((Fintype.card κ : ℝ))⁻¹ * ((1 - F * F : Matrix ι ι ℝ) j i) else 0)) :
      ℝ) : ℂ) := by
  unfold Zout tensorSq bell
  simp only [Fintype.sum_prod_type, chan_single]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single i]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_eq_single j]
    · simp only [and_self, if_true]
      ring
    · intro j' _ hj'
      simp [Ne.symm hj']
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro i' _ hi'
    refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun j' _ => ?_))
    simp [Ne.symm hi']
  · intro h; exact absurd (Finset.mem_univ i) h

lemma dsum (M N : Matrix ι ι ℝ) : ∑ i, ∑ j, M j i * N j i = (M * Nᵀ).trace := by
  simp only [trace, diag, mul_apply, transpose_apply]
  rw [Finset.sum_comm]

lemma dsum4 (p q r s : ℝ) (M N M' N' : Matrix ι ι ℝ) :
    ∑ i, ∑ j, (p * M j i + q * N j i) * (r * M' j i + s * N' j i) =
      p * r * (M * M'ᵀ).trace + p * s * (M * N'ᵀ).trace + q * r * (N * M'ᵀ).trace +
        q * s * (N * N'ᵀ).trace := by
  rw [← dsum, ← dsum, ← dsum, ← dsum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

variable (W : κ → Matrix ι ι ℝ) (F : Matrix ι ι ℝ)

/-- The pieces of `Z_F - Z_0` (with `E = 1 - F²`). -/
noncomputable def T1 (a a' b b' : κ) : ℝ :=
  ((W b)ᵀ * W a * (1 - F * F) * (W a')ᵀ * W b').trace
noncomputable def T2 (a a' b b' : κ) : ℝ :=
  ((W b)ᵀ * W a * (W a')ᵀ * W b' * (1 - F * F)).trace
noncomputable def T3 (a a' b b' : κ) : ℝ :=
  ((W b)ᵀ * W a * (1 - F * F) * (W a')ᵀ * W b' * (1 - F * F)).trace
noncomputable def Yp (a a' b b' : κ) : ℝ :=
  (if a' = b' then (F * (W b)ᵀ * W a * F * (1 - F * F)).trace else 0) +
  (if a = b then ((1 - F * F) * F * (W a')ᵀ * W b' * F).trace else 0) +
  (if a = b ∧ a' = b' then ((1 - F * F) * (1 - F * F)).trace else 0)

lemma Zdiff_apply (hFs : Fᵀ = F) (a a' b b' : κ) :
    Zout W F (a, a') (b, b') - Zout W 1 (a, a') (b, b') =
      ((((Fintype.card ι : ℝ))⁻¹ * (((Fintype.card κ : ℝ))⁻¹) ^ 2 *
        (T3 W F a a' b b' - T1 W F a a' b b' - T2 W F a a' b b' + Yp W F a a' b b') : ℝ) : ℂ) := by
  rw [Zout_apply, Zout_apply, ← Complex.ofReal_sub]
  congr 1
  set d := ((Fintype.card κ : ℝ))⁻¹ with hd
  set E := (1 - F * F : Matrix ι ι ℝ) with hE
  have hite : ∀ (c : Prop) [Decidable c] (x : ℝ), (if c then d * x else 0) = (if c then d else 0) * x :=
    fun c _ x => by split_ifs <;> ring
  simp only [hite]
  rw [dsum4, dsum4]
  have hEt : Eᵀ = E := by rw [hE, transpose_sub, transpose_one, transpose_mul, hFs]
  have hGt : ∀ s t : κ, (F * (W t)ᵀ * W s * F)ᵀ = F * (W s)ᵀ * W t * F := by
    intro s t
    rw [transpose_mul, transpose_mul, transpose_mul, transpose_transpose, hFs]
    simp only [Matrix.mul_assoc]
  have hG1t : ∀ s t : κ, (1 * (W t)ᵀ * W s * 1 : Matrix ι ι ℝ)ᵀ = (W s)ᵀ * W t := by
    intro s t; simp [transpose_mul]
  have h11 : (1 - 1 * 1 : Matrix ι ι ℝ) = 0 := by simp
  simp only [hGt, hEt, h11, hG1t]
  -- the main term
  have hmain : ((F * (W b)ᵀ * W a * F) * (F * (W a')ᵀ * W b' * F)).trace =
      ((W b)ᵀ * W a * (F * F) * (W a')ᵀ * W b' * (F * F)).trace := by
    rw [show (F * (W b)ᵀ * W a * F) * (F * (W a')ᵀ * W b' * F) =
        F * ((W b)ᵀ * W a * (F * F) * (W a')ᵀ * W b' * F) by simp only [Matrix.mul_assoc],
      trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hFF : F * F = 1 - E := by rw [hE]; abel
  rw [hmain, hFF]
  have hexp : ((W b)ᵀ * W a * (1 - E) * (W a')ᵀ * W b' * (1 - E)).trace =
      ((W b)ᵀ * W a * ((W a')ᵀ * W b')).trace - T1 W F a a' b b' - T2 W F a a' b b' +
        T3 W F a a' b b' := by
    unfold T1 T2 T3
    rw [← hE]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, trace_sub]
    simp only [Matrix.mul_assoc]
    ring
  rw [hexp]
  unfold Yp
  rw [← hE]
  simp only [zero_mul, mul_zero, add_zero, Matrix.mul_zero, Matrix.zero_mul, trace_zero]
  by_cases hab : a = b <;> by_cases hab' : a' = b' <;> simp [hab, hab', hd, Matrix.mul_assoc] <;>
    ring

/-! ### Properties of the pieces -/

lemma one_sub_sq_posSemidef (hFs : Fᵀ = F) (hF0 : F.PosSemidef)
    (hF1 : (1 - F).PosSemidef) : (1 - F * F).PosSemidef := by
  have hFh : Fᴴ = F := by rw [conjTranspose_eq_transpose_of_trivial, hFs]
  have h1h : (1 - F)ᴴ = 1 - F := by rw [conjTranspose_sub, conjTranspose_one, hFh]
  have h1 : ((1 - F)ᴴ * F * (1 - F)).PosSemidef := hF0.conjTranspose_mul_mul_same (1 - F)
  have h2 : (Fᴴ * (1 - F) * F).PosSemidef := hF1.conjTranspose_mul_mul_same F
  rw [hFh] at h2; rw [h1h] at h1
  have : 1 - F * F = (1 - F) + ((1 - F) * F * (1 - F) + F * (1 - F) * F) := by noncomm_ring
  rw [this]
  exact hF1.add (h1.add h2)

/-- `|tr(E O)| ≤ tr E` for `E ⪰ 0` and orthogonal `O`. -/
lemma abs_trace_mul_orth_le {E O : Matrix ι ι ℝ} (hE : E.PosSemidef)
    (hO : O ∈ Matrix.orthogonalGroup ι ℝ) : |(E * O).trace| ≤ E.trace := by
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hE
  have hOO : Oᵀ * O = 1 := (Matrix.mem_orthogonalGroup_iff' ι ℝ).mp hO
  have hOO' : O * Oᵀ = 1 := (Matrix.mem_orthogonalGroup_iff ι ℝ).mp hO
  rw [hv, Finset.sum_mul, trace_sum, trace_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
  simp only [star_trivial]
  rw [vecMulVec_mul, trace_vecMulVec, trace_vecMulVec]
  -- `|v ⬝ (v ᵥ* O)| ≤ v ⬝ v`
  have hcs : |v k ⬝ᵥ (v k ᵥ* O)| ≤ Real.sqrt (v k ⬝ᵥ v k) * Real.sqrt ((v k ᵥ* O) ⬝ᵥ (v k ᵥ* O)) := by
    have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |v k i|) (fun i => |(v k ᵥ* O) i|)
    simp only [sq_abs] at this
    calc |v k ⬝ᵥ (v k ᵥ* O)| ≤ ∑ i, |v k i| * |(v k ᵥ* O) i| := by
          unfold dotProduct
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl (fun i _ => abs_mul _ _)
      _ ≤ _ := by
          convert this using 2 <;> simp [dotProduct, sq]
  have hO2 : (v k ᵥ* O) ⬝ᵥ (v k ᵥ* O) = v k ⬝ᵥ v k := by
    rw [← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hOO', one_mulVec]
  have h0 : 0 ≤ v k ⬝ᵥ v k := Finset.sum_nonneg (fun i _ => mul_self_nonneg (v k i))
  rw [hO2, Real.mul_self_sqrt h0] at hcs
  exact hcs

lemma transpose_mem_orth {A : Matrix ι ι ℝ} (hA : A ∈ Matrix.orthogonalGroup ι ℝ) :
    Aᵀ ∈ Matrix.orthogonalGroup ι ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff' ι ℝ).mp hA

lemma T1_bound (hW : ∀ s, W s ∈ Matrix.orthogonalGroup ι ℝ) (hE : (1 - F * F).PosSemidef)
    (a a' b b' : κ) : |T1 W F a a' b b'| ≤ (1 - F * F).trace := by
  unfold T1
  have e : ((W b)ᵀ * W a * (1 - F * F) * (W a')ᵀ * W b').trace =
      ((1 - F * F) * ((W a')ᵀ * W b' * (W b)ᵀ * W a)).trace := by
    rw [show (W b)ᵀ * W a * (1 - F * F) * (W a')ᵀ * W b' =
        ((W b)ᵀ * W a) * ((1 - F * F) * ((W a')ᵀ * W b')) by simp only [Matrix.mul_assoc],
      trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e]
  apply abs_trace_mul_orth_le hE
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
    (transpose_mem_orth (hW a')) (hW b')) (transpose_mem_orth (hW b))) (hW a)

lemma T2_bound (hW : ∀ s, W s ∈ Matrix.orthogonalGroup ι ℝ) (hE : (1 - F * F).PosSemidef)
    (a a' b b' : κ) : |T2 W F a a' b b'| ≤ (1 - F * F).trace := by
  unfold T2
  rw [trace_mul_comm]
  apply abs_trace_mul_orth_le hE
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
    (transpose_mem_orth (hW b)) (hW a)) (transpose_mem_orth (hW a'))) (hW b')

/-- The symmetry `T1(y, x) = T2(x, y)`. -/
lemma T1_swap (hFs : Fᵀ = F) (a a' b b' : κ) : T1 W F b b' a a' = T2 W F a a' b b' := by
  unfold T1 T2
  rw [← trace_transpose]
  simp only [transpose_mul, transpose_transpose, transpose_sub, transpose_one, hFs]
  rw [show (W a')ᵀ * (W b' * ((1 - F * F) * ((W b)ᵀ * W a))) =
    ((W a')ᵀ * W b' * (1 - F * F)) * ((W b)ᵀ * W a) by simp only [Matrix.mul_assoc],
    trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-! ### Gram representations -/

/-- `T3` is the Gram matrix of the vectors `W_a E W_{a'}ᵀ`. -/
noncomputable def B3 : Matrix (ι × ι) (κ × κ) ℝ :=
  fun pq x => (W x.1 * (1 - F * F) * (W x.2)ᵀ) pq.1 pq.2

lemma gram3 (hFs : Fᵀ = F) (x y : κ × κ) : ((B3 W F)ᵀ * B3 W F) x y = T3 W F x.1 x.2 y.1 y.2 := by
  have hEt : (1 - F * F)ᵀ = 1 - F * F := by rw [transpose_sub, transpose_one, transpose_mul, hFs]
  have e1 : ((B3 W F)ᵀ * B3 W F) x y = ∑ p, ∑ q, (W x.1 * (1 - F * F) * (W x.2)ᵀ) p q *
      (W y.1 * (1 - F * F) * (W y.2)ᵀ) p q := by
    simp only [mul_apply, transpose_apply, B3]
    rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [e1]
  have e2 : ∀ M N : Matrix ι ι ℝ, ∑ p, ∑ q, M p q * N p q = (M * Nᵀ).trace := by
    intro M N; simp [trace, mul_apply, transpose_apply]
  rw [e2]
  unfold T3
  simp only [transpose_mul, transpose_transpose, hEt]
  rw [show W x.1 * (1 - F * F) * (W x.2)ᵀ * (W y.2 * ((1 - F * F) * (W y.1)ᵀ)) =
      (W x.1 * (1 - F * F) * (W x.2)ᵀ * W y.2 * (1 - F * F)) * (W y.1)ᵀ by
    simp only [Matrix.mul_assoc], trace_mul_comm]
  simp only [Matrix.mul_assoc]

variable {r : ℕ} (v : Fin r → ι → ℝ)

noncomputable def B1 : Matrix (Fin r × κ × ι) (κ × κ) ℝ :=
  fun t x => if x.2 = t.2.1 then (W x.1 *ᵥ (F *ᵥ v t.1)) t.2.2 else 0

noncomputable def B2 : Matrix (Fin r × κ × ι) (κ × κ) ℝ :=
  fun t x => if x.1 = t.2.1 then (W x.2 *ᵥ (F *ᵥ v t.1)) t.2.2 else 0

lemma trace_mul_E (hv : 1 - F * F = ∑ k, vecMulVec (v k) (v k)) (M : Matrix ι ι ℝ) :
    (M * (1 - F * F)).trace = ∑ k, v k ⬝ᵥ (M *ᵥ v k) := by
  rw [hv, Finset.mul_sum, trace_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

lemma dot_aux (hFs : Fᵀ = F) (A B : Matrix ι ι ℝ) (u : ι → ℝ) :
    u ⬝ᵥ ((F * Aᵀ * B * F) *ᵥ u) = (A *ᵥ (F *ᵥ u)) ⬝ᵥ (B *ᵥ (F *ᵥ u)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, dotProduct_mulVec,
    vecMul_transpose, ← mulVec_transpose, hFs]

lemma gram1 (hFs : Fᵀ = F) (hv : 1 - F * F = ∑ k, vecMulVec (v k) (v k)) (x y : κ × κ) :
    ((B1 W F v)ᵀ * B1 W F v) x y =
      if x.2 = y.2 then (F * (W y.1)ᵀ * W x.1 * F * (1 - F * F)).trace else 0 := by
  rw [trace_mul_E F v hv]
  simp only [mul_apply, transpose_apply, B1, Fintype.sum_prod_type]
  split_ifs with h
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_eq_single x.2]
    · simp only [if_true, h]
      rw [dot_aux F hFs, dotProduct_comm]
      simp [dotProduct]
    · intro c _ hc; simp [Ne.symm hc]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · refine Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun c _ =>
      Finset.sum_eq_zero (fun l _ => ?_)))
    by_cases hc : x.2 = c
    · have : y.2 ≠ c := fun h' => h (hc.trans h'.symm)
      simp [hc, this]
    · simp [hc]

lemma gram2 (hFs : Fᵀ = F) (hv : 1 - F * F = ∑ k, vecMulVec (v k) (v k)) (x y : κ × κ) :
    ((B2 W F v)ᵀ * B2 W F v) x y =
      if x.1 = y.1 then ((1 - F * F) * F * (W x.2)ᵀ * W y.2 * F).trace else 0 := by
  rw [show (1 - F * F) * F * (W x.2)ᵀ * W y.2 * F = (1 - F * F) * (F * (W x.2)ᵀ * W y.2 * F) by
    simp only [Matrix.mul_assoc], trace_mul_comm, trace_mul_E F v hv]
  simp only [mul_apply, transpose_apply, B2, Fintype.sum_prod_type]
  split_ifs with h
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_eq_single x.1]
    · simp only [if_true, h]
      rw [dot_aux F hFs]
      simp [dotProduct]
    · intro c _ hc; simp [Ne.symm hc]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · refine Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun c _ =>
      Finset.sum_eq_zero (fun l _ => ?_)))
    by_cases hc : x.1 = c
    · have : y.1 ≠ c := fun h' => h (hc.trans h'.symm)
      simp [hc, this]
    · simp [hc]

lemma toC_posSemidef' {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}
    (hA : A.PosSemidef) : (toC A).PosSemidef := by
  obtain ⟨k, w, hw⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  have : toC A = ∑ j, vecMulVec (fun i => ((w j i : ℝ) : ℂ))
      (star (fun i => ((w j i : ℝ) : ℂ))) := by
    rw [hw]; ext i i'
    simp [toC, vecMulVec_apply, Matrix.sum_apply]
  rw [this]
  exact posSemidef_sum _ (fun j _ => posSemidef_vecMulVec_self_star _)

lemma posSemidef_transpose_mul_self' {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (B : Matrix m p ℝ) : (Bᵀ * B).PosSemidef := by
  have := Matrix.posSemidef_conjTranspose_mul_self B
  rwa [conjTranspose_eq_transpose_of_trivial] at this

end Z

end L44

open L44 in
theorem solution {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (W : κ → Matrix ι ι ℝ) (hW : ∀ s, W s ∈ Matrix.orthogonalGroup ι ℝ)
    (F : Matrix ι ι ℝ) (hFs : Fᵀ = F) (hF0 : F.PosSemidef) (hF1 : (1 - F).PosSemidef) :
    traceNorm (Zout W F - Zout W 1) / 2 ≤ ((Fintype.card κ : ℝ) + 1) * ntr (1 - F * F) := by
  classical
  have hEpsd : (1 - F * F).PosSemidef := one_sub_sq_posSemidef F hFs hF0 hF1
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hEpsd
  have hv' : 1 - F * F = ∑ k, vecMulVec (v k) (v k) := by simpa using hv
  have hWW : ∀ s, (W s)ᵀ * W s = 1 := fun s => (Matrix.mem_orthogonalGroup_iff' ι ℝ).mp (hW s)
  set E : Matrix ι ι ℝ := 1 - F * F with hE
  set c : ℝ := ((Fintype.card ι : ℝ))⁻¹ * (((Fintype.card κ : ℝ))⁻¹) ^ 2 with hc
  set Preal : Matrix (κ × κ) (κ × κ) ℝ := (B3 W F)ᵀ * B3 W F + (B1 W F v)ᵀ * B1 W F v +
    (B2 W F v)ᵀ * B2 W F v + (E * E).trace • (1 : Matrix (κ × κ) (κ × κ) ℝ) with hPreal
  set Rreal : Matrix (κ × κ) (κ × κ) ℝ :=
    fun x y => T1 W F x.1 x.2 y.1 y.2 + T2 W F x.1 x.2 y.1 y.2 with hRreal
  have hP_entry : ∀ x y : κ × κ, Preal x y = T3 W F x.1 x.2 y.1 y.2 + Yp W F x.1 x.2 y.1 y.2 := by
    intro x y
    simp only [hPreal, Matrix.add_apply, Matrix.smul_apply, gram3 W F hFs, gram1 W F v hFs hv',
      gram2 W F v hFs hv', Yp, one_apply, Prod.ext_iff, smul_eq_mul]
    by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;> simp [h1, h2] <;> ring
  -- the decomposition `Z_F - Z_0 = P - R`
  have hX : Zout W F - Zout W 1 = toC (c • Preal) - toC (c • Rreal) := by
    ext ⟨a, a'⟩ ⟨b, b'⟩
    rw [Matrix.sub_apply, Zdiff_apply W F hFs, Matrix.sub_apply]
    have e1 : toC (c • Preal) (a, a') (b, b') = ((c * Preal (a, a') (b, b') : ℝ) : ℂ) := rfl
    have e2 : toC (c • Rreal) (a, a') (b, b') =
        ((c * (T1 W F a a' b b' + T2 W F a a' b b') : ℝ) : ℂ) := rfl
    rw [e1, e2, hP_entry, hc]
    push_cast
    ring
  -- positivity of `P`
  have hEE : 0 ≤ (E * E).trace := by
    have hEt : Eᵀ = E := by rw [hE, transpose_sub, transpose_one, transpose_mul, hFs]
    have : (E * E).trace = ∑ i, ∑ j, E i j ^ 2 := by
      simp only [trace, diag, mul_apply]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      have := congrFun (congrFun hEt j) i
      simp only [transpose_apply] at this
      rw [this]; ring
    rw [this]; positivity
  have hPreal_psd : Preal.PosSemidef := by
    rw [hPreal]
    refine (((posSemidef_transpose_mul_self' _).add (posSemidef_transpose_mul_self' _)).add
      (posSemidef_transpose_mul_self' _)).add (PosSemidef.one.smul hEE)
  have hc0 : 0 ≤ c := by positivity
  have hPpsd : (toC (c • Preal)).PosSemidef := toC_posSemidef' (hPreal_psd.smul hc0)
  -- `R` is Hermitian
  have hRsymm : ∀ x y, Rreal y x = Rreal x y := by
    intro x y
    simp only [hRreal]
    rw [← T1_swap W F hFs y.1 y.2 x.1 x.2, ← T1_swap W F hFs x.1 x.2 y.1 y.2]
    ring
  have hRh : (toC (c • Rreal)).IsHermitian := by
    ext x y
    simp only [conjTranspose_apply, toC, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      RCLike.star_def, Complex.conj_ofReal, hRsymm]
  have hXh : (Zout W F - Zout W 1).IsHermitian := by
    rw [hX]; exact hPpsd.isHermitian.sub hRh
  obtain ⟨U, hU1, hU2, hU3⟩ := exists_sign hXh
  -- the trace of `P`
  have hdiag : ∀ x : κ × κ, Preal x x = 2 * E.trace := by
    intro x
    rw [hP_entry]
    unfold T3 Yp
    simp only [and_self, if_true]
    rw [← hE]
    have e1 : ((W x.1)ᵀ * W x.1 * E * (W x.2)ᵀ * W x.2 * E).trace = (E * E).trace := by
      rw [show (W x.1)ᵀ * W x.1 * E * (W x.2)ᵀ * W x.2 * E =
        ((W x.1)ᵀ * W x.1) * E * ((W x.2)ᵀ * W x.2) * E by simp only [Matrix.mul_assoc],
        hWW, hWW, Matrix.one_mul, Matrix.mul_one]
    have e2 : (F * (W x.1)ᵀ * W x.1 * F * E).trace = (F * F * E).trace := by
      rw [show F * (W x.1)ᵀ * W x.1 * F * E = F * ((W x.1)ᵀ * W x.1) * F * E by
        simp only [Matrix.mul_assoc], hWW, Matrix.mul_one]
    have e3 : (E * F * (W x.2)ᵀ * W x.2 * F).trace = (F * F * E).trace := by
      rw [show E * F * (W x.2)ᵀ * W x.2 * F = E * F * ((W x.2)ᵀ * W x.2) * F by
        simp only [Matrix.mul_assoc], hWW, Matrix.mul_one,
        show E * F * F = E * (F * F) by rw [Matrix.mul_assoc], trace_mul_comm]
    have e4 : (E * E).trace + (F * F * E).trace = E.trace := by
      rw [← trace_add, ← Matrix.add_mul, hE, sub_add_cancel, Matrix.one_mul]
    rw [e1, e2, e3]
    linarith
  have htrP : RCLike.re (toC (c • Preal)).trace ≤ 2 * ntr (1 - F * F) := by
    have e : (toC (c • Preal)).trace = ((c * ∑ x : κ × κ, Preal x x : ℝ) : ℂ) := by
      simp only [trace, diag, toC, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      rw [Finset.mul_sum]
    rw [e, RCLike.re_to_complex, Complex.ofReal_re]
    simp only [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod]
    unfold ntr
    rw [← hE]
    have hEtr : 0 ≤ E.trace := hEpsd.trace_nonneg
    have hD : ((Fintype.card κ : ℝ))⁻¹ ^ 2 * ((Fintype.card κ * Fintype.card κ : ℕ) : ℝ) ≤ 1 := by
      rcases Nat.eq_zero_or_pos (Fintype.card κ) with h | h
      · simp [h]
      · push_cast
        field_simp
        rfl
    rw [hc]
    have hn : 0 ≤ ((Fintype.card ι : ℝ))⁻¹ := by positivity
    nlinarith [mul_nonneg hn hEtr]
  -- the Hilbert-Schmidt norm of `R`
  have hEtr : 0 ≤ E.trace := hEpsd.trace_nonneg
  have hRentry : ∀ x y, ‖toC (c • Rreal) x y‖ ≤ c * (2 * E.trace) := by
    intro x y
    have e : toC (c • Rreal) x y =
        ((c * (T1 W F x.1 x.2 y.1 y.2 + T2 W F x.1 x.2 y.1 y.2) : ℝ) : ℂ) := rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc0]
    apply mul_le_mul_of_nonneg_left _ hc0
    have h1 := T1_bound W F hW hEpsd x.1 x.2 y.1 y.2
    have h2 := T2_bound W F hW hEpsd x.1 x.2 y.1 y.2
    rw [← hE] at h1 h2
    calc |T1 W F x.1 x.2 y.1 y.2 + T2 W F x.1 x.2 y.1 y.2|
        ≤ |T1 W F x.1 x.2 y.1 y.2| + |T2 W F x.1 x.2 y.1 y.2| := abs_add_le _ _
      _ ≤ 2 * E.trace := by linarith
  have hX0 : 0 ≤ c * (2 * E.trace) := by positivity
  have hHS : hsNorm (toC (c • Rreal)) ≤
      ((Fintype.card κ : ℝ) * Fintype.card κ) * (c * (2 * E.trace)) := by
    unfold hsNorm
    rw [show ((Fintype.card κ : ℝ) * Fintype.card κ) * (c * (2 * E.trace)) =
      Real.sqrt ((((Fintype.card κ : ℝ) * Fintype.card κ) * (c * (2 * E.trace))) ^ 2) by
        rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    calc ∑ x, ∑ y, ‖toC (c • Rreal) x y‖ ^ 2 ≤ ∑ x : κ × κ, ∑ y : κ × κ, (c * (2 * E.trace)) ^ 2 :=
          Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hRentry x y) 2))
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
          push_cast; ring
  rw [← hU3, hX, Matrix.mul_sub, trace_sub, map_sub]
  have h1 := re_tr_psd_le U _ hU1 hPpsd
  have h2 := norm_tr_le U (toC (c • Rreal)) hU2
  have h2' : -RCLike.re (U * toC (c • Rreal)).trace ≤ ‖(U * toC (c • Rreal)).trace‖ := by
    have := RCLike.abs_re_le_norm (U * toC (c • Rreal)).trace
    have := neg_abs_le (RCLike.re (U * toC (c • Rreal)).trace)
    linarith
  have hsq : Real.sqrt (Fintype.card (κ × κ) : ℝ) = Fintype.card κ := by
    rw [Fintype.card_prod]; push_cast; exact Real.sqrt_mul_self (Nat.cast_nonneg _)
  rw [hsq] at h2
  have hD : ((Fintype.card κ : ℝ) * Fintype.card κ) * c ≤ ((Fintype.card ι : ℝ))⁻¹ := by
    rw [hc]
    rcases Nat.eq_zero_or_pos (Fintype.card κ) with h | h
    · simp [h]
    · have hk : (0 : ℝ) < Fintype.card κ := by exact_mod_cast h
      have hn : 0 ≤ ((Fintype.card ι : ℝ))⁻¹ := by positivity
      rw [show ((Fintype.card κ : ℝ) * Fintype.card κ) * (((Fintype.card ι : ℝ))⁻¹ *
          (((Fintype.card κ : ℝ))⁻¹) ^ 2) = ((Fintype.card ι : ℝ))⁻¹ by field_simp]
  have hntr : ntr (1 - F * F) = ((Fintype.card ι : ℝ))⁻¹ * E.trace := by unfold ntr; rw [← hE]
  have hk0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have h3 : (Fintype.card κ : ℝ) * hsNorm (toC (c • Rreal)) ≤
      (Fintype.card κ : ℝ) * (2 * ntr (1 - F * F)) := by
    apply mul_le_mul_of_nonneg_left _ hk0
    calc hsNorm (toC (c • Rreal)) ≤ ((Fintype.card κ : ℝ) * Fintype.card κ) * (c * (2 * E.trace)) :=
          hHS
      _ = (((Fintype.card κ : ℝ) * Fintype.card κ) * c) * (2 * E.trace) := by ring
      _ ≤ ((Fintype.card ι : ℝ))⁻¹ * (2 * E.trace) :=
          mul_le_mul_of_nonneg_right hD (by positivity)
      _ = 2 * ntr (1 - F * F) := by rw [hntr]; ring
  nlinarith [h1, h2, h2', htrP, h3]
