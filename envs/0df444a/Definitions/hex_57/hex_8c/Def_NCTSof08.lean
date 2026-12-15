-- Prove2me | Definitions.hex_57.hex_8c.Def_NCTSof08
-- name    : NCTSof08
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:14:23.963739+00:00
-- url     : https://prove2.me/theorems/578c25c3-4370-57bb-a92d-aefce306e7cd
-- title:
--   Dense finite descriptions of strategies
-- statement:
--   Gaussian rational data approximate finite-dimensional strategies in norm. The value estimates justify using the corresponding finite descriptions to witness strict lower bounds on game scores.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/ValueApprox/RawComplete.lean
--   Companion modules in the same revision include MIPRE.Foundations.ValueApprox.Gaussian, MIPRE.Foundations.ValueApprox.Norms, MIPRE.Foundations.ValueApprox.Dense, MIPRE.Foundations.ValueApprox.Strategy, MIPRE.Foundations.ValueApprox.RawStrategy.

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.List.GetD
import Definitions.hex_50.hex_aa.Def_NCTSof07
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_f4.hex_19.Def_NCTSof02

/- MIPRE.Foundations.ValueApprox.Gaussian -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# Gaussian rationals, and matrices with entries in a subfield

The enumeration of `lem:value-lower-approx` ranges over strategies whose matrices and state
have entries in the Gaussian rationals `ℚ(i)`. This file provides

* `GaussianRat`, the subfield of `ℂ` of numbers with rational real and imaginary parts, closed
  under complex conjugation (`GaussianRat.star_mem`) and dense (`GaussianRat.exists_norm_sub_le`);
* `EntriesIn K M`, "all entries of `M` lie in the subfield `K`", with its closure under the ring
  operations, conjugate transposition, Kronecker products, determinants, adjugates, inverses and
  hence the Cayley transform (`EntriesIn.cayley`) — which is how the enumeration reaches exact
  unitaries;
* entrywise rounding to Gaussian rationals, for matrices (`exists_entriesIn_norm_sub_le`), vectors
  (`exists_forall_mem_norm_sub_le`) and, preserving skew-Hermiticity by re-symmetrizing the
  rounded matrix, for skew-Hermitian matrices (`IsSkewHermitian.exists_entriesIn_norm_sub_le`).
-/

namespace MIPRE.ValueApprox

open Matrix
open scoped Kronecker

/-! ## The Gaussian rationals -/

/-- The Gaussian rationals `ℚ(i)`, as a subfield of `ℂ`: the numbers whose real and imaginary
parts are rational. -/
def GaussianRat : Subfield ℂ where
  carrier := {z | (∃ a : ℚ, (a : ℝ) = z.re) ∧ ∃ b : ℚ, (b : ℝ) = z.im}
  zero_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  one_mem' := ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
  add_mem' := by
    rintro z w ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    exact ⟨⟨a + c, by simp [ha, hc]⟩, ⟨b + d, by simp [hb, hd]⟩⟩
  neg_mem' := by
    rintro z ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨-a, by simp [ha]⟩, ⟨-b, by simp [hb]⟩⟩
  mul_mem' := by
    rintro z w ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    exact ⟨⟨a * c - b * d, by simp [Complex.mul_re, ha, hb, hc, hd]⟩,
      ⟨a * d + b * c, by simp [Complex.mul_im, ha, hb, hc, hd]⟩⟩
  inv_mem' := by
    rintro z ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a / (a * a + b * b), ?_⟩, ⟨-b / (a * a + b * b), ?_⟩⟩
    · rw [Complex.inv_re, Complex.normSq_apply]
      push_cast
      rw [ha, hb]
    · rw [Complex.inv_im, Complex.normSq_apply]
      push_cast
      rw [ha, hb]

namespace GaussianRat

theorem mem_iff {z : ℂ} :
    z ∈ GaussianRat ↔ (∃ a : ℚ, (a : ℝ) = z.re) ∧ ∃ b : ℚ, (b : ℝ) = z.im :=
  Iff.rfl

theorem ratCast_mem (q : ℚ) : (q : ℂ) ∈ GaussianRat := ⟨⟨q, by simp⟩, ⟨0, by simp⟩⟩

theorem I_mem : Complex.I ∈ GaussianRat := ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩

theorem star_mem {z : ℂ} (hz : z ∈ GaussianRat) : star z ∈ GaussianRat := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hz
  exact ⟨⟨a, by simp [ha]⟩, ⟨-b, by simp [hb]⟩⟩

theorem mem_iff_exists_eq {z : ℂ} : z ∈ GaussianRat ↔ ∃ a b : ℚ, z = a + b * Complex.I := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨a, b, Complex.ext (by simp [ha]) (by simp [hb])⟩
  · rintro ⟨a, b, rfl⟩
    exact add_mem (ratCast_mem a) (mul_mem (ratCast_mem b) I_mem)

/-- Every complex number is within `η` of a Gaussian rational. -/
theorem exists_norm_sub_le (z : ℂ) {η : ℝ} (hη : 0 < η) : ∃ w ∈ GaussianRat, ‖z - w‖ ≤ η := by
  obtain ⟨a, ha⟩ := exists_rat_near z.re (half_pos hη)
  obtain ⟨b, hb⟩ := exists_rat_near z.im (half_pos hη)
  refine ⟨(a : ℂ) + (b : ℂ) * Complex.I,
    add_mem (ratCast_mem a) (mul_mem (ratCast_mem b) I_mem), ?_⟩
  calc ‖z - ((a : ℂ) + (b : ℂ) * Complex.I)‖
      ≤ |(z - ((a : ℂ) + (b : ℂ) * Complex.I)).re| +
          |(z - ((a : ℂ) + (b : ℂ) * Complex.I)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ η / 2 + η / 2 := by
        gcongr
        · simpa using ha.le
        · simpa using hb.le
    _ = η := add_halves η

end GaussianRat

/-! ## Matrices with entries in a subfield -/

variable (K : Subfield ℂ)

/-- All entries of `M` lie in the subfield `K`. -/
def EntriesIn {m n : Type*} (M : Matrix m n ℂ) : Prop := ∀ i j, M i j ∈ K

variable {K}

namespace EntriesIn

variable {m n p : Type*} {M N : Matrix m n ℂ}

theorem zero : EntriesIn K (0 : Matrix m n ℂ) := fun _ _ => zero_mem K

theorem add (hM : EntriesIn K M) (hN : EntriesIn K N) : EntriesIn K (M + N) :=
  fun i j => add_mem (hM i j) (hN i j)

theorem sub (hM : EntriesIn K M) (hN : EntriesIn K N) : EntriesIn K (M - N) :=
  fun i j => sub_mem (hM i j) (hN i j)

theorem smul {c : ℂ} (hc : c ∈ K) (hM : EntriesIn K M) : EntriesIn K (c • M) :=
  fun i j => mul_mem hc (hM i j)

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Matrix m n ℂ}
    (hf : ∀ i ∈ s, EntriesIn K (f i)) : EntriesIn K (∑ i ∈ s, f i) := fun i j => by
  rw [Matrix.sum_apply]
  exact sum_mem fun k hk => hf k hk i j

theorem conjTranspose (hK : ∀ z ∈ K, star z ∈ K) (hM : EntriesIn K M) : EntriesIn K Mᴴ :=
  fun i j => hK _ (hM j i)

theorem mul [Fintype n] {N : Matrix n p ℂ} (hM : EntriesIn K M) (hN : EntriesIn K N) :
    EntriesIn K (M * N) := fun i j => by
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hM i k) (hN k j)

theorem one [DecidableEq n] : EntriesIn K (1 : Matrix n n ℂ) := fun i j => by
  rw [Matrix.one_apply]
  split_ifs
  · exact one_mem K
  · exact zero_mem K

theorem patternProj {A : Type*} [DecidableEq n] [DecidableEq A] (r : n → A) (a : A) :
    EntriesIn K (patternProj r a) := fun i j => by
  rw [MIPRE.ValueApprox.patternProj, Matrix.diagonal_apply]
  split_ifs
  · exact one_mem K
  · exact zero_mem K
  · exact zero_mem K

section Square

variable [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}

theorem det_mem (hM : EntriesIn K M) : M.det ∈ K := by
  rw [Matrix.det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem K _) (prod_mem fun i _ => hM _ _)

theorem adjugate (hM : EntriesIn K M) : EntriesIn K M.adjugate := fun i j => by
  rw [Matrix.adjugate_apply]
  refine det_mem fun i' j' => ?_
  rw [Matrix.updateRow_apply]
  split_ifs with h
  · rw [Pi.single_apply]
    split_ifs
    · exact one_mem K
    · exact zero_mem K
  · exact hM _ _

theorem inv (hM : EntriesIn K M) : EntriesIn K M⁻¹ := fun i j => by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact mul_mem (inv_mem hM.det_mem) (hM.adjugate i j)

/-- The Cayley transform of a matrix with entries in `K` has entries in `K`. -/
theorem cayley (hM : EntriesIn K M) : EntriesIn K (cayley M) :=
  (one.sub hM).mul (one.add hM).inv

end Square

end EntriesIn

/-! ## Rounding to Gaussian rationals -/

/-- Entrywise rounding of a matrix to Gaussian rationals. -/
theorem exists_entriesIn_norm_sub_le {m n : Type*} (M : Matrix m n ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ R : Matrix m n ℂ, EntriesIn GaussianRat R ∧ ∀ i j, ‖M i j - R i j‖ ≤ η := by
  choose R hR hRη using fun i j => GaussianRat.exists_norm_sub_le (M i j) hη
  exact ⟨Matrix.of R, hR, hRη⟩

/-- Entrywise rounding of a vector to Gaussian rationals. -/
theorem exists_forall_mem_norm_sub_le {n : Type*} (v : n → ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ w : n → ℂ, (∀ i, w i ∈ GaussianRat) ∧ ∀ i, ‖v i - w i‖ ≤ η := by
  choose w hw hwη using fun i => GaussianRat.exists_norm_sub_le (v i) hη
  exact ⟨w, hw, hwη⟩

/-- Rounding a skew-Hermitian matrix `S` entrywise to `R`, then re-symmetrizing to
`(R - Rᴴ) / 2`, gives a skew-Hermitian Gaussian-rational matrix within the same entrywise
distance of `S`. -/
theorem IsSkewHermitian.exists_entriesIn_norm_sub_le {n : Type*} {S : Matrix n n ℂ}
    (hS : IsSkewHermitian S) {η : ℝ} (hη : 0 < η) :
    ∃ T : Matrix n n ℂ, IsSkewHermitian T ∧ EntriesIn GaussianRat T ∧
      ∀ i j, ‖S i j - T i j‖ ≤ η := by
  obtain ⟨R, hR, hRη⟩ := MIPRE.ValueApprox.exists_entriesIn_norm_sub_le S hη
  have h2 : ((2 : ℂ)⁻¹) ∈ GaussianRat := inv_mem (by exact_mod_cast GaussianRat.ratCast_mem 2)
  refine ⟨(2 : ℂ)⁻¹ • (R - Rᴴ), ?_,
    (hR.sub (hR.conjTranspose fun _ => GaussianRat.star_mem)).smul h2, ?_⟩
  · unfold IsSkewHermitian
    rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, ← smul_neg, neg_sub]
    congr 1
    simp
  · intro i j
    have hSij : S i j = -star (S j i) := by
      have h := congrFun (congrFun hS i) j
      rw [conjTranspose_apply, Matrix.neg_apply] at h
      rw [h, neg_neg]
    have hrepr : S i j - ((2 : ℂ)⁻¹ • (R - Rᴴ)) i j
        = (2 : ℂ)⁻¹ * ((S i j - R i j) - star (S j i - R j i)) := by
      rw [Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, smul_eq_mul, star_sub, hSij]
      ring
    have h2' : ‖(2 : ℂ)⁻¹‖ = 2⁻¹ := by simp
    rw [hrepr, norm_mul, h2']
    calc (2 : ℝ)⁻¹ * ‖(S i j - R i j) - star (S j i - R j i)‖
        ≤ 2⁻¹ * (‖S i j - R i j‖ + ‖star (S j i - R j i)‖) := by
          gcongr
          exact norm_sub_le _ _
      _ = 2⁻¹ * (‖S i j - R i j‖ + ‖S j i - R j i‖) := by rw [norm_star]
      _ ≤ 2⁻¹ * (η + η) := by
          gcongr
          · exact hRη i j
          · exact hRη j i
      _ = η := by ring

end MIPRE.ValueApprox

end

/- MIPRE.Foundations.ValueApprox.Norms -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/






section

/-!
# Operator-norm estimates for the enumeration of strategies

The analytic input of `lem:value-lower-approx`, in the L2 operator norm on matrices
(`Matrix.Norms.L2Operator`), with vectors `x : n → ℂ` measured in `ℂ^n` as `toLp 2 x`:

* `IsSkewHermitian.norm_inv_one_add_le`: `‖(1 + S)⁻¹‖ ≤ 1` for skew-Hermitian `S`;
* `norm_cayley_sub_cayley_le`: the Cayley transform is `2`-Lipschitz on skew-Hermitian
  matrices;
* `l2_opNorm_le_card_mul_of_entry_le`: an entrywise bound `δ` gives `‖E‖ ≤ n δ`, which is what
  rounding a matrix entrywise costs;
* unitaries and projections have norm at most `1` (`norm_le_one_of_mem_unitaryGroup`,
  `norm_le_one_of_isProj`).
-/

namespace MIPRE.ValueApprox

open Matrix WithLp
open scoped Matrix.Norms.L2Operator ComplexOrder InnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Vectors of `ℂ^n` -/

omit [DecidableEq n] in
theorem inner_toLp_toLp (x y : n → ℂ) :
    ⟪(toLp 2 x : EuclideanSpace ℂ n), (toLp 2 y : EuclideanSpace ℂ n)⟫_ℂ = star x ⬝ᵥ y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

omit [DecidableEq n] in
theorem norm_sq_toLp (x : n → ℂ) :
    ‖(toLp 2 x : EuclideanSpace ℂ n)‖ ^ 2 = (star x ⬝ᵥ x).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (toLp 2 x : EuclideanSpace ℂ n), inner_toLp_toLp]
  exact RCLike.re_to_complex

omit [DecidableEq n] in
/-- `⟨x, x⟩ = ‖x‖²`, as a complex number. -/
theorem dotProduct_star_self_eq_ofReal (x : n → ℂ) :
    star x ⬝ᵥ x = ((‖(toLp 2 x : EuclideanSpace ℂ n)‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, norm_sq_toLp]
  · rw [Complex.ofReal_im]
    exact (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg x)).2.symm

omit [DecidableEq n] in
theorem norm_toLp_eq_one_of_dotProduct {x : n → ℂ} (h : star x ⬝ᵥ x = 1) :
    ‖(toLp 2 x : EuclideanSpace ℂ n)‖ = 1 := by
  have hsq := norm_sq_toLp x
  rw [h, Complex.one_re] at hsq
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq

theorem norm_toLp_mulVec_le (A : Matrix n n ℂ) (x : n → ℂ) :
    ‖(toLp 2 (A *ᵥ x) : EuclideanSpace ℂ n)‖ ≤ ‖A‖ * ‖(toLp 2 x : EuclideanSpace ℂ n)‖ := by
  have h := (toEuclideanCLM (n := n) (𝕜 := ℂ) A).le_opNorm (toLp 2 x)
  rwa [toEuclideanCLM_toLp, l2_opNorm_toEuclideanCLM] at h

/-- `|⟨x, T y⟩| ≤ ‖T‖ ‖x‖ ‖y‖`. -/
theorem norm_dotProduct_mulVec_le (T : Matrix n n ℂ) (x y : n → ℂ) :
    ‖star x ⬝ᵥ (T *ᵥ y)‖ ≤
      ‖T‖ * ‖(toLp 2 x : EuclideanSpace ℂ n)‖ * ‖(toLp 2 y : EuclideanSpace ℂ n)‖ := by
  rw [← inner_toLp_toLp]
  calc ‖⟪(toLp 2 x : EuclideanSpace ℂ n), (toLp 2 (T *ᵥ y) : EuclideanSpace ℂ n)⟫_ℂ‖
      ≤ ‖(toLp 2 x : EuclideanSpace ℂ n)‖ * ‖(toLp 2 (T *ᵥ y) : EuclideanSpace ℂ n)‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖(toLp 2 x : EuclideanSpace ℂ n)‖ * (‖T‖ * ‖(toLp 2 y : EuclideanSpace ℂ n)‖) := by
        gcongr
        exact norm_toLp_mulVec_le T y
    _ = _ := by ring

/-- The operator norm is bounded by any uniform bound on vectors. -/
theorem l2_opNorm_le_of_forall {A : Matrix n n ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : n → ℂ, ‖(toLp 2 (A *ᵥ x) : EuclideanSpace ℂ n)‖ ≤
      c * ‖(toLp 2 x : EuclideanSpace ℂ n)‖) : ‖A‖ ≤ c := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have e : toEuclideanCLM (n := n) (𝕜 := ℂ) A x = toLp 2 (A *ᵥ ofLp x) := by
    rw [← toEuclideanCLM_toLp, toLp_ofLp]
  rw [e]
  simpa using h (ofLp x)

/-! ## Skew-Hermitian matrices and the Cayley transform -/

namespace IsSkewHermitian

variable {S T : Matrix n n ℂ}

/-- `‖(1 + S) x‖ ≥ ‖x‖` for skew-Hermitian `S`: the cross term of `‖x + S x‖²` vanishes. -/
theorem norm_toLp_le_norm_toLp_one_add_mulVec (hS : IsSkewHermitian S) (x : n → ℂ) :
    ‖(toLp 2 x : EuclideanSpace ℂ n)‖ ≤
      ‖(toLp 2 ((1 + S) *ᵥ x) : EuclideanSpace ℂ n)‖ := by
  have hsq : ‖(toLp 2 x : EuclideanSpace ℂ n)‖ ^ 2 ≤
      ‖(toLp 2 ((1 + S) *ᵥ x) : EuclideanSpace ℂ n)‖ ^ 2 := by
    rw [Matrix.add_mulVec, one_mulVec, toLp_add, norm_add_sq (𝕜 := ℂ), inner_toLp_toLp,
      RCLike.re_to_complex, hS.re_dotProduct_mulVec, mul_zero, add_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- `‖(1 + S)⁻¹‖ ≤ 1` for skew-Hermitian `S`. -/
theorem norm_inv_one_add_le (hS : IsSkewHermitian S) : ‖(1 + S)⁻¹‖ ≤ 1 := by
  refine l2_opNorm_le_of_forall zero_le_one fun x => ?_
  rw [one_mul]
  have hdet : IsUnit (1 + S).det := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit_one_add
  have hx : (1 + S) *ᵥ ((1 + S)⁻¹ *ᵥ x) = x := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  calc ‖(toLp 2 ((1 + S)⁻¹ *ᵥ x) : EuclideanSpace ℂ n)‖
      ≤ ‖(toLp 2 ((1 + S) *ᵥ ((1 + S)⁻¹ *ᵥ x)) : EuclideanSpace ℂ n)‖ :=
        hS.norm_toLp_le_norm_toLp_one_add_mulVec _
    _ = ‖(toLp 2 x : EuclideanSpace ℂ n)‖ := by rw [hx]

end IsSkewHermitian

/-- The resolvent identity for the Cayley transform. -/
theorem cayley_sub_cayley {S T : Matrix n n ℂ} (hS : IsSkewHermitian S) (hT : IsSkewHermitian T) :
    cayley S - cayley T = (2 : ℂ) • ((1 + S)⁻¹ * (T - S) * (1 + T)⁻¹) := by
  rw [cayley_eq hS.isUnit_one_add, cayley_eq hT.isUnit_one_add, sub_sub_sub_cancel_right,
    ← smul_sub]
  congr 1
  have hdS := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit_one_add
  have hdT := (Matrix.isUnit_iff_isUnit_det _).mp hT.isUnit_one_add
  have h : T - S = (1 + T) - (1 + S) := by abel
  rw [h, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc (1 + S)⁻¹ (1 + T) (1 + T)⁻¹,
    Matrix.mul_nonsing_inv _ hdT, Matrix.mul_one, Matrix.nonsing_inv_mul _ hdS, Matrix.one_mul]

/-- The Cayley transform is `2`-Lipschitz on skew-Hermitian matrices. -/
theorem norm_cayley_sub_cayley_le {S T : Matrix n n ℂ} (hS : IsSkewHermitian S)
    (hT : IsSkewHermitian T) : ‖cayley S - cayley T‖ ≤ 2 * ‖S - T‖ := by
  have h3 : ‖(1 + S)⁻¹ * (T - S) * (1 + T)⁻¹‖ ≤ ‖S - T‖ := by
    calc ‖(1 + S)⁻¹ * (T - S) * (1 + T)⁻¹‖ ≤ ‖(1 + S)⁻¹‖ * ‖T - S‖ * ‖(1 + T)⁻¹‖ :=
          norm_mul₃_le
      _ ≤ 1 * ‖T - S‖ * 1 := by
          gcongr
          · exact hS.norm_inv_one_add_le
          · exact hT.norm_inv_one_add_le
      _ = ‖S - T‖ := by rw [one_mul, mul_one, norm_sub_rev]
  rw [cayley_sub_cayley hS hT, norm_smul]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  linarith

/-! ## Entrywise bounds -/

/-- An entrywise bound gives an operator-norm bound with a factor of the dimension. -/
theorem l2_opNorm_le_card_mul_of_entry_le {E : Matrix n n ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i j, ‖E i j‖ ≤ δ) : ‖E‖ ≤ Fintype.card n * δ := by
  refine l2_opNorm_le_of_forall (by positivity) fun x => ?_
  have hrow : ∀ i, ‖(E *ᵥ x) i‖ ≤ δ * ∑ j, ‖x j‖ := fun i => by
    simp only [mulVec, dotProduct]
    calc ‖∑ j, E i j * x j‖ ≤ ∑ j, ‖E i j * x j‖ := norm_sum_le _ _
      _ = ∑ j, ‖E i j‖ * ‖x j‖ := by simp
      _ ≤ ∑ j, δ * ‖x j‖ :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h i j) (norm_nonneg _)
      _ = δ * ∑ j, ‖x j‖ := by rw [Finset.mul_sum]
  have hcs : (∑ j, ‖x j‖) ^ 2 ≤ Fintype.card n * ∑ j, ‖x j‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖x j‖)
  have hsq : ‖(toLp 2 (E *ᵥ x) : EuclideanSpace ℂ n)‖ ^ 2 ≤
      (Fintype.card n * δ * ‖(toLp 2 x : EuclideanSpace ℂ n)‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    calc ∑ i, ‖(E *ᵥ x) i‖ ^ 2 ≤ ∑ i, (δ * ∑ j, ‖x j‖) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2
      _ = Fintype.card n * (δ ^ 2 * (∑ j, ‖x j‖) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]
      _ ≤ Fintype.card n * (δ ^ 2 * (Fintype.card n * ∑ j, ‖x j‖ ^ 2)) := by gcongr
      _ = (Fintype.card n * δ) ^ 2 * ∑ j, ‖x j‖ ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-! ## Vectors with small entries -/

omit [DecidableEq n] in
/-- An entrywise bound on a vector gives a norm bound with a factor of the dimension. -/
theorem norm_toLp_le_card_mul_of_forall_norm_le {v : n → ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i, ‖v i‖ ≤ δ) : ‖(toLp 2 v : EuclideanSpace ℂ n)‖ ≤ Fintype.card n * δ := by
  have hsq : ‖(toLp 2 v : EuclideanSpace ℂ n)‖ ^ 2 ≤ (Fintype.card n * δ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : n, δ ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
      _ = Fintype.card n * δ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card n : ℝ) ^ 2 * δ ^ 2 := by
          gcongr
          exact_mod_cast Nat.le_self_pow two_ne_zero _
      _ = (Fintype.card n * δ) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

omit [DecidableEq n] in
/-- Normalizing a vector `u` near a unit vector `ψ` keeps it near `ψ`:
`‖u / ‖u‖ - ψ‖ ≤ 2 ‖u - ψ‖`. -/
theorem norm_toLp_normalize_sub_le (u ψ : n → ℂ)
    (hψ : ‖(toLp 2 ψ : EuclideanSpace ℂ n)‖ = 1) (hu : u ≠ 0) :
    ‖(toLp 2 (((‖(toLp 2 u : EuclideanSpace ℂ n)‖ : ℂ)⁻¹) • u - ψ) : EuclideanSpace ℂ n)‖ ≤
      2 * ‖(toLp 2 (u - ψ) : EuclideanSpace ℂ n)‖ := by
  set r : ℝ := ‖(toLp 2 u : EuclideanSpace ℂ n)‖ with hr
  have hrpos : 0 < r := norm_pos_iff.mpr (by simpa using hu)
  have h1 : (toLp 2 ((r : ℂ)⁻¹ • u - ψ) : EuclideanSpace ℂ n) =
      ((r : ℂ)⁻¹ • toLp 2 u - toLp 2 u) + (toLp 2 u - toLp 2 ψ) := by
    rw [toLp_sub, toLp_smul]
    abel
  have h2 : ‖(r : ℂ)⁻¹ • (toLp 2 u : EuclideanSpace ℂ n) - toLp 2 u‖ ≤
      ‖(toLp 2 (u - ψ) : EuclideanSpace ℂ n)‖ := by
    have e : (r : ℂ)⁻¹ • (toLp 2 u : EuclideanSpace ℂ n) - toLp 2 u =
        (((r⁻¹ - 1 : ℝ)) : ℂ) • toLp 2 u := by
      push_cast
      rw [sub_smul, one_smul]
    rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |r⁻¹ - 1| * r = |(r⁻¹ - 1) * r| := by rw [abs_mul, abs_of_pos hrpos]
      _ = |1 - r| := by rw [sub_mul, inv_mul_cancel₀ hrpos.ne', one_mul]
      _ = |‖(toLp 2 ψ : EuclideanSpace ℂ n)‖ - ‖(toLp 2 u : EuclideanSpace ℂ n)‖| := by
          rw [hψ]
      _ ≤ ‖(toLp 2 ψ : EuclideanSpace ℂ n) - toLp 2 u‖ := abs_norm_sub_norm_le _ _
      _ = ‖(toLp 2 (u - ψ) : EuclideanSpace ℂ n)‖ := by rw [norm_sub_rev, toLp_sub]
  have h3 : ‖(toLp 2 u : EuclideanSpace ℂ n) - toLp 2 ψ‖ =
      ‖(toLp 2 (u - ψ) : EuclideanSpace ℂ n)‖ := by rw [toLp_sub]
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  linarith

/-! ## Kronecker products -/

section Kronecker

open scoped Kronecker

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
theorem kronecker_one_mulVec (X : Matrix m m ℂ) (v : m × n → ℂ) (i : m) (j : n) :
    ((X ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ v) (i, j) = (X *ᵥ fun k => v (k, j)) i := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

omit [DecidableEq n] in
theorem one_kronecker_mulVec (Y : Matrix n n ℂ) (v : m × n → ℂ) (i : m) (j : n) :
    (((1 : Matrix m m ℂ) ⊗ₖ Y) *ᵥ v) (i, j) = (Y *ᵥ fun l => v (i, l)) j := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- `‖X ⊗ 1‖ ≤ ‖X‖`: `X ⊗ 1` acts as `X` on each column. -/
theorem norm_kronecker_one_le (X : Matrix m m ℂ) : ‖X ⊗ₖ (1 : Matrix n n ℂ)‖ ≤ ‖X‖ := by
  refine l2_opNorm_le_of_forall (norm_nonneg _) fun v => ?_
  have hsq : ‖(toLp 2 ((X ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ v) : EuclideanSpace ℂ (m × n))‖ ^ 2 ≤
      (‖X‖ * ‖(toLp 2 v : EuclideanSpace ℂ (m × n))‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Finset.sum_comm]
    calc ∑ j, ∑ i, ‖((X ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ v) (i, j)‖ ^ 2
        = ∑ j, ‖(toLp 2 (X *ᵥ fun k => v (k, j)) : EuclideanSpace ℂ m)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun i _ => by rw [kronecker_one_mulVec]
      _ ≤ ∑ j, (‖X‖ * ‖(toLp 2 fun k => v (k, j) : EuclideanSpace ℂ m)‖) ^ 2 :=
          Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (norm_toLp_mulVec_le X _) 2
      _ = ‖X‖ ^ 2 * ∑ i, ∑ j, ‖v (i, j)‖ ^ 2 := by
          simp only [mul_pow, EuclideanSpace.norm_sq_eq]
          rw [← Finset.mul_sum, Finset.sum_comm]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- `‖1 ⊗ Y‖ ≤ ‖Y‖`: `1 ⊗ Y` acts as `Y` on each row. -/
theorem norm_one_kronecker_le (Y : Matrix n n ℂ) : ‖(1 : Matrix m m ℂ) ⊗ₖ Y‖ ≤ ‖Y‖ := by
  refine l2_opNorm_le_of_forall (norm_nonneg _) fun v => ?_
  have hsq : ‖(toLp 2 (((1 : Matrix m m ℂ) ⊗ₖ Y) *ᵥ v) : EuclideanSpace ℂ (m × n))‖ ^ 2 ≤
      (‖Y‖ * ‖(toLp 2 v : EuclideanSpace ℂ (m × n))‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    calc ∑ i, ∑ j, ‖(((1 : Matrix m m ℂ) ⊗ₖ Y) *ᵥ v) (i, j)‖ ^ 2
        = ∑ i, ‖(toLp 2 (Y *ᵥ fun l => v (i, l)) : EuclideanSpace ℂ n)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun j _ => by rw [one_kronecker_mulVec]
      _ ≤ ∑ i, (‖Y‖ * ‖(toLp 2 fun l => v (i, l) : EuclideanSpace ℂ n)‖) ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (norm_toLp_mulVec_le Y _) 2
      _ = ‖Y‖ ^ 2 * ∑ i, ∑ j, ‖v (i, j)‖ ^ 2 := by
          simp only [mul_pow, EuclideanSpace.norm_sq_eq]
          rw [← Finset.mul_sum]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- The L2 operator norm is submultiplicative for Kronecker products. -/
theorem norm_kronecker_le (X : Matrix m m ℂ) (Y : Matrix n n ℂ) : ‖X ⊗ₖ Y‖ ≤ ‖X‖ * ‖Y‖ := by
  have h : X ⊗ₖ Y = (X ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ Y) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [h]
  calc ‖(X ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ Y)‖
      ≤ ‖X ⊗ₖ (1 : Matrix n n ℂ)‖ * ‖(1 : Matrix m m ℂ) ⊗ₖ Y‖ := norm_mul_le _ _
    _ ≤ ‖X‖ * ‖Y‖ :=
        mul_le_mul (norm_kronecker_one_le X) (norm_one_kronecker_le Y) (norm_nonneg _)
          (norm_nonneg _)

end Kronecker

/-! ## Conjugation -/

/-- `V P Vᴴ` is `2`-Lipschitz in `V` when all matrices have norm at most `1`. -/
theorem norm_mul_mul_conjTranspose_sub_le {V W P : Matrix n n ℂ} (hV : ‖V‖ ≤ 1) (hW : ‖W‖ ≤ 1)
    (hP : ‖P‖ ≤ 1) : ‖V * P * Vᴴ - W * P * Wᴴ‖ ≤ 2 * ‖V - W‖ := by
  have h : V * P * Vᴴ - W * P * Wᴴ = (V - W) * P * Vᴴ + W * P * (V - W)ᴴ := by
    rw [conjTranspose_sub]
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [h]
  calc ‖(V - W) * P * Vᴴ + W * P * (V - W)ᴴ‖
      ≤ ‖(V - W) * P * Vᴴ‖ + ‖W * P * (V - W)ᴴ‖ := norm_add_le _ _
    _ ≤ ‖V - W‖ * ‖P‖ * ‖Vᴴ‖ + ‖W‖ * ‖P‖ * ‖(V - W)ᴴ‖ := add_le_add norm_mul₃_le norm_mul₃_le
    _ ≤ ‖V - W‖ * 1 * 1 + 1 * 1 * ‖V - W‖ := by
        rw [l2_opNorm_conjTranspose, l2_opNorm_conjTranspose]
        gcongr
    _ = 2 * ‖V - W‖ := by ring

/-! ## Unitaries and projections -/

theorem norm_toLp_mulVec_eq_of_mem_unitaryGroup {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (x : n → ℂ) :
    ‖(toLp 2 (U *ᵥ x) : EuclideanSpace ℂ n)‖ = ‖(toLp 2 x : EuclideanSpace ℂ n)‖ := by
  have h : ‖(toLp 2 (U *ᵥ x) : EuclideanSpace ℂ n)‖ ^ 2 =
      ‖(toLp 2 x : EuclideanSpace ℂ n)‖ ^ 2 := by
    rw [norm_sq_toLp, norm_sq_toLp, ← dotProduct_conjTranspose_mul_self,
      ← star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU, one_mulVec]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem norm_le_one_of_mem_unitaryGroup {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    ‖U‖ ≤ 1 :=
  l2_opNorm_le_of_forall zero_le_one fun x => by
    rw [norm_toLp_mulVec_eq_of_mem_unitaryGroup hU, one_mul]

/-- A self-adjoint idempotent has norm at most `1`. -/
theorem norm_le_one_of_isProj {P : Matrix n n ℂ} (hP : Pᴴ = P) (hPP : P * P = P) : ‖P‖ ≤ 1 := by
  refine l2_opNorm_le_of_forall zero_le_one fun x => ?_
  rw [one_mul]
  have hsq : ‖(toLp 2 (P *ᵥ x) : EuclideanSpace ℂ n)‖ ^ 2 ≤
      ‖(toLp 2 x : EuclideanSpace ℂ n)‖ * ‖(toLp 2 (P *ᵥ x) : EuclideanSpace ℂ n)‖ := by
    rw [norm_sq_toLp, ← dotProduct_conjTranspose_mul_self, hP, hPP, ← inner_toLp_toLp]
    exact re_inner_le_norm (𝕜 := ℂ) _ _
  rcases (norm_nonneg (toLp 2 (P *ᵥ x) : EuclideanSpace ℂ n)).lt_or_eq with hpos | hzero
  · rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq hpos
  · rw [← hzero]
    exact norm_nonneg _

namespace IsPVM

variable {A : Type*} [Fintype A] {M : A → Matrix n n ℂ}

theorem norm_le_one (hM : IsPVM M) (a : A) : ‖M a‖ ≤ 1 :=
  norm_le_one_of_isProj (hM.conjTranspose_eq a) (hM.mul_self a)

end IsPVM

end MIPRE.ValueApprox

end

/- MIPRE.Foundations.ValueApprox.Dense -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Gaussian-rational unitaries and projective measurements are dense

* `exists_unitary_entriesIn_norm_smul_sub_le`: up to a unit phase, every unitary is within `η`
  (in operator norm) of a unitary with Gaussian-rational entries — the Cayley transform of an
  entrywise rounding of the skew-Hermitian Cayley preimage;
* `IsPVM.exists_entriesIn_norm_sub_le`: every projective measurement is within `η`, element by
  element, of a projective measurement with Gaussian-rational entries — conjugate the coordinate
  pattern of `IsPVM.exists_unitary_pattern` by the approximating unitary.

This is the density half of `lem:value-lower-approx`, and the point where the Lean route departs
from the paper's: the paper rounds the measurement operators themselves and repairs the result
into a POVM (its Claims "Stability" and "Density"); here the rounding happens at the level of the
skew-Hermitian generator, so that the rounded object is an exact projective measurement and no
repair is needed.
-/

namespace MIPRE.ValueApprox

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Up to a unit phase `z`, every unitary `U` is within `η` of a Gaussian-rational unitary. -/
theorem exists_unitary_entriesIn_norm_smul_sub_le {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ V : Matrix n n ℂ, V ∈ Matrix.unitaryGroup n ℂ ∧
      EntriesIn GaussianRat V ∧ ‖z • U - V‖ ≤ η := by
  obtain ⟨z, hz, hz1⟩ := exists_norm_eq_one_isUnit_one_add_smul U
  obtain ⟨S, hS, hSU⟩ := exists_isSkewHermitian_cayley_eq (smul_mem_unitaryGroup hU hz) hz1
  have hδ : 0 < η / (2 * (Fintype.card n + 1)) := by positivity
  obtain ⟨T, hT, hTK, hTη⟩ := hS.exists_entriesIn_norm_sub_le hδ
  refine ⟨z, hz, cayley T, cayley_mem_unitaryGroup hT, hTK.cayley, ?_⟩
  have hST : ‖S - T‖ ≤ η / 2 := by
    have hc : (0 : ℝ) ≤ Fintype.card n := by positivity
    calc ‖S - T‖ ≤ Fintype.card n * (η / (2 * (Fintype.card n + 1))) :=
          l2_opNorm_le_card_mul_of_entry_le hδ.le fun i j => by
            rw [Matrix.sub_apply]
            exact hTη i j
      _ ≤ η / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  calc ‖z • U - cayley T‖ = ‖cayley S - cayley T‖ := by rw [hSU]
    _ ≤ 2 * ‖S - T‖ := norm_cayley_sub_cayley_le hS hT
    _ ≤ 2 * (η / 2) := by gcongr
    _ = η := by ring

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Every projective measurement is within `η`, element by element, of a projective measurement
with Gaussian-rational entries. -/
theorem IsPVM.exists_entriesIn_norm_sub_le {M : A → Matrix n n ℂ} (hM : IsPVM M) {η : ℝ}
    (hη : 0 < η) :
    ∃ M' : A → Matrix n n ℂ, IsPVM M' ∧ (∀ a, EntriesIn GaussianRat (M' a)) ∧
      ∀ a, ‖M a - M' a‖ ≤ η := by
  obtain ⟨U, r, hUr⟩ := hM.exists_unitary_pattern
  obtain ⟨z, hz, V, hV, hVK, hVη⟩ :=
    exists_unitary_entriesIn_norm_smul_sub_le U.2 (half_pos hη)
  refine ⟨fun a => V * patternProj r a * Vᴴ, (isPVM_patternProj r).conj ⟨V, hV⟩, fun a =>
    (hVK.mul (EntriesIn.patternProj r a)).mul (hVK.conjTranspose fun _ => GaussianRat.star_mem),
    fun a => ?_⟩
  rw [hUr a, Matrix.star_eq_conjTranspose,
    ← smul_mul_mul_conjTranspose_smul (U : Matrix n n ℂ) (patternProj r a) hz]
  calc ‖z • (U : Matrix n n ℂ) * patternProj r a * (z • (U : Matrix n n ℂ))ᴴ -
        V * patternProj r a * Vᴴ‖
      ≤ 2 * ‖z • (U : Matrix n n ℂ) - V‖ :=
        norm_mul_mul_conjTranspose_sub_le
          (norm_le_one_of_mem_unitaryGroup (smul_mem_unitaryGroup U.2 hz))
          (norm_le_one_of_mem_unitaryGroup hV) ((isPVM_patternProj r).norm_le_one a)
    _ ≤ 2 * (η / 2) := by gcongr
    _ = η := by ring

end MIPRE.ValueApprox

end

/- MIPRE.Foundations.ValueApprox.Strategy -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Exact strategies, and the quantum value from below

The mathematical core of `lem:value-lower-approx` (`MIP* ⊆ RE`): the quantum value of a game
exceeds a threshold `t` if and only if some *exact strategy* with Gaussian-rational entries has
value exceeding `t` (`MIPRE.ValueApprox.lt_quantumValue_iff`). Exact strategies
(`MIPRE.ValueApprox.ExactStrategy`) are the raw data of a tensor-product strategy with an
unnormalized state — dimensions, measurement operators, a state vector — with validity
(`ExactStrategy.IsValid`: projective measurements, nonzero state) a separate predicate, so that
the data can be enumerated and validity checked; their value (`ExactStrategy.value`) is the
Born-rule sum divided by `‖u‖²`, a rational function of the entries. The computability layer
enumerates the Gaussian-rational ones.

* Soundness (`ExactStrategy.value_le_quantumValue`): valid data describes a tensor-product
  strategy (`ExactStrategy.toStrategy`, normalizing the state) of the same value.
* Density (`exists_exactStrategy_value_gt`): every tensor-product strategy is approximated in
  value by valid Gaussian-rational exact strategies. The measurement operators are approximated
  by exact Gaussian-rational projective measurements (`IsPVM.exists_entriesIn_norm_sub_le`) and
  the state is rounded entrywise; the value is Lipschitz in the data (`abs_bornValue_sub_le`),
  with the crude but sufficient constant `4 |A| |B|`.

This departs from the paper's proof of statement (S) in `cor:mip-re`, which enumerates
*approximate* candidates — Gaussian-rational tuples satisfying relaxed POVM constraints — and
repairs each into an exact POVM by `T ↦ T^{-1/2}` conjugation (its Claims "Stability" and
"Density", with the explicit slack `Δ(d, k)`). Rounding at the level of the skew-Hermitian Cayley
generator (`MIPRE.Foundations.ValueApprox.Dense`) makes every candidate exact, so no repair, no
slack and no positive-semidefiniteness test are needed; the biconditional is then sharp.
-/

namespace MIPRE.ValueApprox

open Matrix WithLp
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder InnerProductSpace

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-! ## The Born functional and its perturbation -/

section Born

variable {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

/-- The value in `G` of the strategy data `(P, Q, ψ)` — `TensorProductStrategy.value` on
unbundled data; the state need not be normalized. -/
noncomputable def bornValue (G : Game X Y A B) (P : X → A → Matrix dA dA ℂ)
    (Q : Y → B → Matrix dB dB ℂ) (ψ : dA × dB → ℂ) : ℝ :=
  ∑ x, ∑ y, ∑ a, ∑ b,
    G.μ x y * (if G.D x y a b then 1 else 0) * (star ψ ⬝ᵥ ((P x a ⊗ₖ Q y b) *ᵥ ψ)).re

theorem _root_.MIPRE.TensorProductStrategy.value_eq_bornValue {G : Game X Y A B}
    (S : TensorProductStrategy G) : S.value = bornValue G S.PA.M S.PB.M S.ψ := rfl

/-- The Born term `re ⟨ψ, (P ⊗ Q) ψ⟩` is Lipschitz in the operators and in the unit state. -/
theorem abs_re_dotProduct_kronecker_sub_le (P P' : Matrix dA dA ℂ) (Q Q' : Matrix dB dB ℂ)
    {ψ ψ' : dA × dB → ℂ} (hψ : ‖(toLp 2 ψ : EuclideanSpace ℂ (dA × dB))‖ = 1)
    (hψ' : ‖(toLp 2 ψ' : EuclideanSpace ℂ (dA × dB))‖ = 1) :
    |(star ψ ⬝ᵥ ((P ⊗ₖ Q) *ᵥ ψ)).re - (star ψ' ⬝ᵥ ((P' ⊗ₖ Q') *ᵥ ψ')).re| ≤
      ‖P - P'‖ * ‖Q‖ + ‖P'‖ * ‖Q - Q'‖ +
        2 * (‖P'‖ * ‖Q'‖) * ‖(toLp 2 (ψ - ψ') : EuclideanSpace ℂ (dA × dB))‖ := by
  have h1 : ‖star ψ ⬝ᵥ (((P - P') ⊗ₖ Q) *ᵥ ψ)‖ ≤ ‖P - P'‖ * ‖Q‖ := by
    calc ‖star ψ ⬝ᵥ (((P - P') ⊗ₖ Q) *ᵥ ψ)‖
        ≤ ‖(P - P') ⊗ₖ Q‖ * ‖(toLp 2 ψ : EuclideanSpace ℂ (dA × dB))‖ *
            ‖(toLp 2 ψ : EuclideanSpace ℂ (dA × dB))‖ := norm_dotProduct_mulVec_le _ _ _
      _ = ‖(P - P') ⊗ₖ Q‖ := by rw [hψ, mul_one, mul_one]
      _ ≤ ‖P - P'‖ * ‖Q‖ := norm_kronecker_le _ _
  have h2 : ‖star ψ ⬝ᵥ ((P' ⊗ₖ (Q - Q')) *ᵥ ψ)‖ ≤ ‖P'‖ * ‖Q - Q'‖ := by
    calc ‖star ψ ⬝ᵥ ((P' ⊗ₖ (Q - Q')) *ᵥ ψ)‖
        ≤ ‖P' ⊗ₖ (Q - Q')‖ * ‖(toLp 2 ψ : EuclideanSpace ℂ (dA × dB))‖ *
            ‖(toLp 2 ψ : EuclideanSpace ℂ (dA × dB))‖ := norm_dotProduct_mulVec_le _ _ _
      _ = ‖P' ⊗ₖ (Q - Q')‖ := by rw [hψ, mul_one, mul_one]
      _ ≤ ‖P'‖ * ‖Q - Q'‖ := norm_kronecker_le _ _
  have h3 : ‖star (ψ - ψ') ⬝ᵥ ((P' ⊗ₖ Q') *ᵥ ψ)‖ ≤
      ‖P'‖ * ‖Q'‖ * ‖(toLp 2 (ψ - ψ') : EuclideanSpace ℂ (dA × dB))‖ := by
    calc ‖star (ψ - ψ') ⬝ᵥ ((P' ⊗ₖ Q') *ᵥ ψ)‖
        ≤ ‖P' ⊗ₖ Q'‖ * ‖(toLp 2 (ψ - ψ') : EuclideanSpace ℂ (dA × dB))‖ *
            ‖(toLp 2 ψ : EuclideanSpace ℂ (dA × dB))‖ := norm_dotProduct_mulVec_le _ _ _
      _ ≤ ‖P'‖ * ‖Q'‖ * ‖(toLp 2 (ψ - ψ') : EuclideanSpace ℂ (dA × dB))‖ * 1 := by
          rw [hψ]
          gcongr
          exact norm_kronecker_le _ _
      _ = _ := by ring
  have h4 : ‖star ψ' ⬝ᵥ ((P' ⊗ₖ Q') *ᵥ (ψ - ψ'))‖ ≤
      ‖P'‖ * ‖Q'‖ * ‖(toLp 2 (ψ - ψ') : EuclideanSpace ℂ (dA × dB))‖ := by
    calc ‖star ψ' ⬝ᵥ ((P' ⊗ₖ Q') *ᵥ (ψ - ψ'))‖
        ≤ ‖P' ⊗ₖ Q'‖ * ‖(toLp 2 ψ' : EuclideanSpace ℂ (dA × dB))‖ *
            ‖(toLp 2 (ψ - ψ') : EuclideanSpace ℂ (dA × dB))‖ := norm_dotProduct_mulVec_le _ _ _
      _ ≤ ‖P'‖ * ‖Q'‖ * 1 * ‖(toLp 2 (ψ - ψ') : EuclideanSpace ℂ (dA × dB))‖ := by
          rw [hψ']
          gcongr
          exact norm_kronecker_le _ _
      _ = _ := by ring
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [dotProduct_kronecker_perturb]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add norm_add₃_le le_rfl).trans ?_
  linarith

/-- A `μ`-weighted, `D`-selected difference of Born sums is bounded termwise: if every term
moves by at most `c`, the sum moves by at most `|A| |B| c`. -/
theorem abs_sum_sub_sum_le (G : Game X Y A B) (t t' : X → Y → A → B → ℝ) {c : ℝ}
    (h : ∀ x y a b, |t x y a b - t' x y a b| ≤ c) :
    |(∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * (if G.D x y a b then 1 else 0) * t x y a b) -
      ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * (if G.D x y a b then 1 else 0) * t' x y a b| ≤
      Fintype.card A * Fintype.card B * c := by
  have hterm : ∀ x y a b,
      |G.μ x y * (if G.D x y a b then 1 else 0) * (t x y a b - t' x y a b)| ≤
        G.μ x y * c := by
    intro x y a b
    have hμ := G.μ_nonneg x y
    have hD : |if G.D x y a b then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> simp
    calc |G.μ x y * (if G.D x y a b then 1 else 0) * (t x y a b - t' x y a b)|
        = G.μ x y * |if G.D x y a b then (1 : ℝ) else 0| * |t x y a b - t' x y a b| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hμ]
      _ ≤ G.μ x y * 1 * c :=
          mul_le_mul (mul_le_mul_of_nonneg_left hD hμ) (h x y a b) (abs_nonneg _)
            (by linarith)
      _ = G.μ x y * c := by ring
  have key : ∀ x y,
      |∑ a, ∑ b, G.μ x y * (if G.D x y a b then 1 else 0) * (t x y a b - t' x y a b)| ≤
        Fintype.card A * Fintype.card B * (G.μ x y * c) := by
    intro x y
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a, |∑ b, G.μ x y * (if G.D x y a b then 1 else 0) * (t x y a b - t' x y a b)|
        ≤ ∑ a, ∑ b, |G.μ x y * (if G.D x y a b then 1 else 0) * (t x y a b - t' x y a b)| :=
          Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : A, ∑ _b : B, G.μ x y * c :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm x y a b
      _ = Fintype.card A * Fintype.card B * (G.μ x y * c) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ x, |∑ y, ∑ a, ∑ b, G.μ x y * (if G.D x y a b then 1 else 0) * (t x y a b - t' x y a b)|
      ≤ ∑ x, ∑ y,
          |∑ a, ∑ b, G.μ x y * (if G.D x y a b then 1 else 0) * (t x y a b - t' x y a b)| :=
        Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, ∑ y, Fintype.card A * Fintype.card B * (G.μ x y * c) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => key x y
    _ = Fintype.card A * Fintype.card B * c * ∑ x, ∑ y, G.μ x y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
    _ = Fintype.card A * Fintype.card B * c := by rw [G.μ_sum_one, mul_one]

/-- The value is Lipschitz in the strategy data: if every measurement operator moves by at most
`η` in operator norm and the unit state by at most `η`, the value moves by at most
`4 |A| |B| η`. -/
theorem abs_bornValue_sub_le (G : Game X Y A B) {P P' : X → A → Matrix dA dA ℂ}
    {Q Q' : Y → B → Matrix dB dB ℂ} {ψ ψ' : dA × dB → ℂ}
    (hP' : ∀ x, IsPVM (P' x)) (hQ : ∀ y, IsPVM (Q y)) (hQ' : ∀ y, IsPVM (Q' y))
    (hψ : ‖(toLp 2 ψ : EuclideanSpace ℂ (dA × dB))‖ = 1)
    (hψ' : ‖(toLp 2 ψ' : EuclideanSpace ℂ (dA × dB))‖ = 1) {η : ℝ}
    (hPη : ∀ x a, ‖P x a - P' x a‖ ≤ η) (hQη : ∀ y b, ‖Q y b - Q' y b‖ ≤ η)
    (hψη : ‖(toLp 2 (ψ - ψ') : EuclideanSpace ℂ (dA × dB))‖ ≤ η) :
    |bornValue G P Q ψ - bornValue G P' Q' ψ'| ≤ Fintype.card A * Fintype.card B * (4 * η) := by
  refine abs_sum_sub_sum_le G (fun x y a b => (star ψ ⬝ᵥ ((P x a ⊗ₖ Q y b) *ᵥ ψ)).re)
    (fun x y a b => (star ψ' ⬝ᵥ ((P' x a ⊗ₖ Q' y b) *ᵥ ψ')).re) fun x y a b => ?_
  refine (abs_re_dotProduct_kronecker_sub_le (P x a) (P' x a) (Q y b) (Q' y b) hψ hψ').trans ?_
  have h1 := (hQ y).norm_le_one b
  have h2 := (hP' x).norm_le_one a
  have h3 := (hQ' y).norm_le_one b
  have h4 := hPη x a
  have h5 := hQη y b
  have hη : 0 ≤ η := (norm_nonneg _).trans hψη
  calc ‖P x a - P' x a‖ * ‖Q y b‖ + ‖P' x a‖ * ‖Q y b - Q' y b‖ +
        2 * (‖P' x a‖ * ‖Q' y b‖) * ‖(toLp 2 (ψ - ψ') : EuclideanSpace ℂ (dA × dB))‖
      ≤ η * 1 + 1 * η + 2 * (1 * 1) * η := by gcongr
    _ = 4 * η := by ring

end Born

/-! ## Exact strategies -/

/-- The raw data of a tensor-product strategy with an unnormalized state: dimensions,
measurement operators, and a state vector. Whether the data describes a strategy is the separate
predicate `ExactStrategy.IsValid`, so that the data can be enumerated and validity checked. -/
structure ExactStrategy (X Y A B : Type*) where
  /-- The dimension of the first player's space. -/
  dA : ℕ
  /-- The dimension of the second player's space. -/
  dB : ℕ
  /-- The first player's measurement operators. -/
  PA : X → A → Matrix (Fin dA) (Fin dA) ℂ
  /-- The second player's measurement operators. -/
  PB : Y → B → Matrix (Fin dB) (Fin dB) ℂ
  /-- The (unnormalized) shared state. -/
  u : Fin dA × Fin dB → ℂ

namespace ExactStrategy

variable (c : ExactStrategy X Y A B)

/-- The data describes a strategy: projective measurements and a nonzero state. -/
structure IsValid : Prop where
  isPVM_A : ∀ x, IsPVM (c.PA x)
  isPVM_B : ∀ y, IsPVM (c.PB y)
  u_ne_zero : c.u ≠ 0

/-- All entries of the data lie in the subfield `K`. -/
def EntriesIn (K : Subfield ℂ) : Prop :=
  (∀ x a, MIPRE.ValueApprox.EntriesIn K (c.PA x a)) ∧
    (∀ y b, MIPRE.ValueApprox.EntriesIn K (c.PB y b)) ∧ ∀ i, c.u i ∈ K

/-- The value of the data in `G`: the Born-rule sum for the unnormalized state, divided by
`‖u‖²`. A rational function of the entries. -/
noncomputable def value (G : Game X Y A B) : ℝ :=
  bornValue G c.PA c.PB c.u / (star c.u ⬝ᵥ c.u).re

/-- The normalized state `u / ‖u‖`. -/
noncomputable def ψ : Fin c.dA × Fin c.dB → ℂ :=
  ((‖(toLp 2 c.u : EuclideanSpace ℂ (Fin c.dA × Fin c.dB))‖ : ℂ)⁻¹) • c.u

theorem star_smul_dotProduct_mulVec_smul {n : Type*} [Fintype n] (k : ℂ) (T : Matrix n n ℂ)
    (u : n → ℂ) : star (k • u) ⬝ᵥ (T *ᵥ (k • u)) = (star k * k) * (star u ⬝ᵥ (T *ᵥ u)) := by
  rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    mul_assoc]

theorem star_ofReal_inv_mul_self (r : ℝ) :
    star ((r : ℂ)⁻¹) * (r : ℂ)⁻¹ = (((r ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

omit [Fintype X] [Fintype Y] in
theorem ψ_unit (hc : c.IsValid) : star c.ψ ⬝ᵥ c.ψ = 1 := by
  have hu : (toLp 2 c.u : EuclideanSpace ℂ (Fin c.dA × Fin c.dB)) ≠ 0 := by
    simpa using hc.u_ne_zero
  have hr : ‖(toLp 2 c.u : EuclideanSpace ℂ (Fin c.dA × Fin c.dB))‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  unfold ψ
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    star_ofReal_inv_mul_self, dotProduct_star_self_eq_ofReal, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (pow_ne_zero 2 hr), Complex.ofReal_one]

omit [Fintype X] [Fintype Y] in
theorem norm_toLp_ψ (hc : c.IsValid) :
    ‖(toLp 2 c.ψ : EuclideanSpace ℂ (Fin c.dA × Fin c.dB))‖ = 1 :=
  norm_toLp_eq_one_of_dotProduct (c.ψ_unit hc)

/-- The tensor-product strategy described by valid data: normalize the state. -/
noncomputable def toStrategy (G : Game X Y A B) (hc : c.IsValid) : TensorProductStrategy G where
  dA := c.dA
  dB := c.dB
  ψ := c.ψ
  ψ_unit := c.ψ_unit hc
  PA := { M := c.PA
          selfAdjoint := fun x a => (hc.isPVM_A x).conjTranspose_eq a
          projective := fun x a => (hc.isPVM_A x).mul_self a
          normalized := fun x => (hc.isPVM_A x).sum_eq_one }
  PB := { M := c.PB
          selfAdjoint := fun y b => (hc.isPVM_B y).conjTranspose_eq b
          projective := fun y b => (hc.isPVM_B y).mul_self b
          normalized := fun y => (hc.isPVM_B y).sum_eq_one }

/-- The value of the data is the value of the strategy it describes. -/
theorem value_toStrategy (G : Game X Y A B) (hc : c.IsValid) :
    (c.toStrategy G hc).value = c.value G := by
  rw [TensorProductStrategy.value_eq_bornValue]
  show bornValue G c.PA c.PB c.ψ = c.value G
  unfold value bornValue
  simp only [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  unfold ψ
  rw [star_smul_dotProduct_mulVec_smul, star_ofReal_inv_mul_self, Complex.re_ofReal_mul,
    ← norm_sq_toLp]
  ring

theorem value_eq_bornValue_ψ (G : Game X Y A B) (hc : c.IsValid) :
    c.value G = bornValue G c.PA c.PB c.ψ :=
  (c.value_toStrategy G hc).symm

/-- Soundness: the value of valid data is at most the quantum value. -/
theorem value_le_quantumValue (G : Game X Y A B) (hc : c.IsValid) :
    c.value G ≤ quantumValue G := by
  rw [← c.value_toStrategy G hc]
  exact le_ciSup (TensorProductStrategy.bddAbove_range_value G) (c.toStrategy G hc)

end ExactStrategy

/-! ## Density -/

/-- Every tensor-product strategy is approximated, in value, by valid Gaussian-rational exact
strategies: round the measurements to exact Gaussian-rational projective measurements and the
state entrywise. -/
theorem exists_exactStrategy_value_gt (G : Game X Y A B) (S : TensorProductStrategy G) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ c : ExactStrategy X Y A B, c.IsValid ∧ c.EntriesIn GaussianRat ∧
      S.value - ε < c.value G := by
  classical
  -- the rounding parameter
  set N : ℝ := Fintype.card A * Fintype.card B with hN
  have hN0 : 0 ≤ N := by positivity
  set η : ℝ := min 1 (ε / (4 * N + 1)) with hη_def
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : N * (4 * η) < ε := by
    calc N * (4 * η) ≤ N * (4 * (ε / (4 * N + 1))) := by gcongr; exact min_le_right _ _
      _ = ε * (4 * N / (4 * N + 1)) := by ring
      _ < ε * 1 := by
          gcongr
          rw [div_lt_one (by positivity)]
          linarith
      _ = ε := mul_one ε
  -- the measurements
  choose PA' hPA' hPA'K hPA'η using fun x => (S.PA.isPVM x).exists_entriesIn_norm_sub_le hη
  choose PB' hPB' hPB'K hPB'η using fun y => (S.PB.isPVM y).exists_entriesIn_norm_sub_le hη
  -- the state
  have hψnorm : ‖(toLp 2 S.ψ : EuclideanSpace ℂ (Fin S.dA × Fin S.dB))‖ = 1 :=
    norm_toLp_eq_one_of_dotProduct S.ψ_unit
  have hδ : 0 < η / (4 * (Fintype.card (Fin S.dA × Fin S.dB) + 1)) := by positivity
  obtain ⟨u, huK, huη⟩ := exists_forall_mem_norm_sub_le S.ψ hδ
  have huψ : ‖(toLp 2 (u - S.ψ) : EuclideanSpace ℂ (Fin S.dA × Fin S.dB))‖ ≤ η / 4 := by
    have hc : (0 : ℝ) ≤ Fintype.card (Fin S.dA × Fin S.dB) := by positivity
    calc ‖(toLp 2 (u - S.ψ) : EuclideanSpace ℂ (Fin S.dA × Fin S.dB))‖
        ≤ Fintype.card (Fin S.dA × Fin S.dB) *
            (η / (4 * (Fintype.card (Fin S.dA × Fin S.dB) + 1))) :=
          norm_toLp_le_card_mul_of_forall_norm_le hδ.le fun i => by
            rw [Pi.sub_apply, norm_sub_rev]
            exact huη i
      _ ≤ η / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, zero_sub, toLp_neg, norm_neg, hψnorm] at huψ
    linarith
  -- assemble the data
  have hvalid : (⟨S.dA, S.dB, PA', PB', u⟩ : ExactStrategy X Y A B).IsValid := ⟨hPA', hPB', hu0⟩
  refine ⟨⟨S.dA, S.dB, PA', PB', u⟩, hvalid, ⟨hPA'K, hPB'K, huK⟩, ?_⟩
  rw [ExactStrategy.value_eq_bornValue_ψ _ G hvalid, TensorProductStrategy.value_eq_bornValue]
  have hψ' := ExactStrategy.norm_toLp_ψ _ hvalid
  have hψψ' : ‖(toLp 2 (S.ψ - (⟨S.dA, S.dB, PA', PB', u⟩ : ExactStrategy X Y A B).ψ) :
      EuclideanSpace ℂ (Fin S.dA × Fin S.dB))‖ ≤ η := by
    rw [toLp_sub, norm_sub_rev, ← toLp_sub]
    calc ‖(toLp 2 ((⟨S.dA, S.dB, PA', PB', u⟩ : ExactStrategy X Y A B).ψ - S.ψ) :
          EuclideanSpace ℂ (Fin S.dA × Fin S.dB))‖
        ≤ 2 * ‖(toLp 2 (u - S.ψ) : EuclideanSpace ℂ (Fin S.dA × Fin S.dB))‖ :=
          norm_toLp_normalize_sub_le u S.ψ hψnorm hu0
      _ ≤ 2 * (η / 4) := by gcongr
      _ ≤ η := by linarith
  have hb := abs_bornValue_sub_le G hPA' (fun y => S.PB.isPVM y) hPB' hψnorm hψ' hPA'η hPB'η hψψ'
  have := (abs_sub_le_iff.mp hb).1
  linarith

/-! ## The quantum value from below -/

/-- The projective measurement on `ℂ¹` that always answers `a₀`. -/
def pointMeasurement (X : Type*) {A : Type*} [Fintype A] [DecidableEq A] (a₀ : A) :
    ProjectiveMeasurement X A (Matrix (Fin 1) (Fin 1) ℂ) where
  M _ a := if a = a₀ then 1 else 0
  selfAdjoint _ a := by split_ifs <;> simp
  projective _ a := by split_ifs <;> simp
  normalized _ := by simp

/-- A strategy exists as soon as both answer alphabets are nonempty: one-dimensional spaces and
the measurements that always answer `a₀`, `b₀`. -/
theorem nonempty_tensorProductStrategy [Nonempty A] [Nonempty B] (G : Game X Y A B) :
    Nonempty (TensorProductStrategy G) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨b₀⟩ := ‹Nonempty B›
  refine ⟨⟨1, 1, fun _ => 1, ?_, pointMeasurement X a₀, pointMeasurement Y b₀⟩⟩
  show ∑ _i : Fin 1 × Fin 1, star (1 : ℂ) * 1 = 1
  simp

/-- **The quantum value from below.** `val*(G) > t` if and only if some valid exact strategy
with Gaussian-rational entries has value greater than `t`. This is the mathematical content of
`lem:value-lower-approx`: the right-hand side is a semi-decidable condition, as the
Gaussian-rational data can be enumerated, validity is a finite set of polynomial identities in
the entries, and the value is a rational function of them. -/
theorem lt_quantumValue_iff [Nonempty A] [Nonempty B] (G : Game X Y A B) (t : ℝ) :
    t < quantumValue G ↔
      ∃ c : ExactStrategy X Y A B, c.IsValid ∧ c.EntriesIn GaussianRat ∧ t < c.value G := by
  constructor
  · intro ht
    have := nonempty_tensorProductStrategy G
    obtain ⟨S, hS⟩ :=
      (lt_ciSup_iff (TensorProductStrategy.bddAbove_range_value G)).mp ht
    obtain ⟨c, hc, hcK, hlt⟩ := exists_exactStrategy_value_gt G S (sub_pos.mpr hS)
    exact ⟨c, hc, hcK, by linarith⟩
  · rintro ⟨c, hc, -, hlt⟩
    exact hlt.trans_le (c.value_le_quantumValue G hc)

end MIPRE.ValueApprox

end

/- MIPRE.Foundations.ValueApprox.RawStrategy -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Raw candidates and the certificate check

The enumeration behind `lem:value-lower-approx` ranges over *raw candidates*
(`MIPRE.ValueApprox.RawStrategy`): a common denominator `k`, two dimensions, the Gaussian-integer
numerators of the measurement operators as lists of list matrices, and the numerators of the
state. A raw candidate denotes an exact strategy (`RawStrategy.interp`), with entries in
`(1/k) ℤ[i]`; the predicate `Check g p q r` says, in exact integer arithmetic, that the candidate
is a valid strategy for the game described by `g` and that its value exceeds `p / q`:

* `IsPVMRaw`: each family of operators is Hermitian, idempotent (`M² = k M`) and sums to `k·1`;
* the state is nonzero;
* `ValueTest`: `p · W · k² · ⟨v, v⟩ < q · numer`, where `numer` is `∑ wt(x,y) ∑ D re ⟨v, (A ⊗ B) v⟩`
  and `W` the total weight (the point mass on `(0,0)` when the weights vanish, as in
  `GameData.toGame`); for `q = 0`, where `p / q = 0`, the test is `0 < numer`.

All of it is primitive recursive (`MIPRE.Foundations.ValueApprox.RawPrimrec`), and
`MIPRE.Foundations.ValueApprox.RawSemantics` proves that `Check g p q r` holds iff `interp r` is
valid with value above `p / q`.
-/

namespace MIPRE.ValueApprox

open HaltingGameValue (GameData)

/-! ## Matrices and vectors as lists -/

/-- A matrix as a list of rows; missing entries read as `0`. -/
abbrev GMat := List (List GInt)

/-- The `(i, j)` entry of a list matrix, `0` when missing. -/
def entry (M : GMat) (i j : ℕ) : GInt := (M.getD i []).getD j GInt.zero

/-- The `i`-th entry of a list vector, `0` when missing. -/
def vget (v : List GInt) (i : ℕ) : GInt := v.getD i GInt.zero

/-- `∑_{l < n} f l` in `GInt`. -/
def gsum (n : ℕ) (f : ℕ → GInt) : GInt := GInt.sum ((List.range n).map f)

/-- `∑_{l < n} f l` in `PInt`. -/
def psum (n : ℕ) (f : ℕ → PInt) : PInt := PInt.sum ((List.range n).map f)

theorem toC_gsum (n : ℕ) (f : ℕ → GInt) :
    (gsum n f).toC = ∑ i ∈ Finset.range n, (f i).toC := by
  induction n with
  | zero => simp [gsum]
  | succ n ih =>
    rw [gsum, List.range_succ, List.map_append, GInt.toC_sum, List.map_append, List.sum_append,
      Finset.sum_range_succ, ← ih, gsum, GInt.toC_sum]
    simp

theorem toInt_psum (n : ℕ) (f : ℕ → PInt) :
    (psum n f).toInt = ∑ i ∈ Finset.range n, (f i).toInt := by
  induction n with
  | zero => simp [psum]
  | succ n ih =>
    rw [psum, List.range_succ, List.map_append, PInt.toInt_sum, List.map_append, List.sum_append,
      Finset.sum_range_succ, ← ih, psum, PInt.toInt_sum]
    simp

/-! ## Raw candidates -/

/-- The raw data of a candidate: a common denominator `k`, the two dimensions, the numerators of
the first and second players' operators (indexed by question, then answer), and the numerators of
the state, in row-major order `(i, j) ↦ i * dB + j`. -/
structure RawStrategy where
  k : ℕ
  dA : ℕ
  dB : ℕ
  QA : List (List GMat)
  QB : List (List GMat)
  v : List GInt

namespace RawStrategy

/-- Raw candidates are tuples. -/
def equivTuple : RawStrategy ≃ ℕ × ℕ × ℕ × List (List GMat) × List (List GMat) × List GInt where
  toFun r := (r.k, r.dA, r.dB, r.QA, r.QB, r.v)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable RawStrategy := Primcodable.ofEquiv _ equivTuple

theorem primrec_equivTuple : Primrec equivTuple := Primrec.of_equiv
theorem primrec_k : Primrec k := Primrec.fst.comp primrec_equivTuple
theorem primrec_dA : Primrec dA := (Primrec.fst.comp Primrec.snd).comp primrec_equivTuple
theorem primrec_dB : Primrec dB :=
  (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp primrec_equivTuple
theorem primrec_QA : Primrec QA :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp primrec_equivTuple
theorem primrec_QB : Primrec QB :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).comp
    primrec_equivTuple
theorem primrec_v : Primrec v :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).comp
    primrec_equivTuple

/-- The numerator matrix of the first player's operator for question `x` and answer `a`. -/
def matA (r : RawStrategy) (x a : ℕ) : GMat := (r.QA.getD x []).getD a []

/-- The numerator matrix of the second player's operator for question `y` and answer `b`. -/
def matB (r : RawStrategy) (y b : ℕ) : GMat := (r.QB.getD y []).getD b []

/-- The exact strategy denoted by raw data, for question alphabet `Fin (nX + 1)` and answer
alphabet `Fin (nA + 1)`: every numerator divided by `k`. -/
noncomputable def interp (nX nA : ℕ) (r : RawStrategy) :
    ExactStrategy (Fin (nX + 1)) (Fin (nX + 1)) (Fin (nA + 1)) (Fin (nA + 1)) where
  dA := r.dA
  dB := r.dB
  PA x a := Matrix.of fun i j => (entry (r.matA x a) i j).toC / r.k
  PB y b := Matrix.of fun i j => (entry (r.matB y b) i j).toC / r.k
  u p := (vget r.v (p.1 * r.dB + p.2)).toC / r.k

end RawStrategy

/-! ## The certificate check -/

/-- The `d × d` matrix `M` is Hermitian. -/
def IsHermRaw (M : GMat) (d : ℕ) : Prop :=
  ∀ i < d, ∀ j < d, GInt.Eq' (entry M i j) (GInt.conj (entry M j i))

/-- `M² = k M`, i.e. `M / k` is idempotent. -/
def IsIdemRaw (M : GMat) (d k : ℕ) : Prop :=
  ∀ i < d, ∀ j < d, GInt.Eq' (gsum d fun l => GInt.mul (entry M i l) (entry M l j))
    (GInt.mul (GInt.ofNat k) (entry M i j))

/-- `∑_{a ≤ nA} Mₐ = k · 1`. -/
def IsSumRaw (Ms : List GMat) (nA d k : ℕ) : Prop :=
  ∀ i < d, ∀ j < d, GInt.Eq' (gsum (nA + 1) fun a => entry (Ms.getD a []) i j)
    (if i = j then GInt.ofNat k else GInt.zero)

/-- `(Mₐ / k)_{a ≤ nA}` is a projective measurement on `ℂ^d`. -/
def IsPVMRaw (Ms : List GMat) (nA d k : ℕ) : Prop :=
  (∀ a < nA + 1, IsHermRaw (Ms.getD a []) d ∧ IsIdemRaw (Ms.getD a []) d k) ∧ IsSumRaw Ms nA d k

/-- The Born numerator `⟨v, (A ⊗ B) v⟩` for `v` of length `dA * dB` in row-major order. -/
def quadRaw (A B : GMat) (dA dB : ℕ) (v : List GInt) : GInt :=
  gsum dA fun i => gsum dB fun j => gsum dA fun k => gsum dB fun l =>
    GInt.mul (GInt.mul (GInt.conj (vget v (i * dB + j))) (GInt.mul (entry A i k) (entry B j l)))
      (vget v (k * dB + l))

/-- The real part of `⟨v, v⟩` for `v` of length `dA * dB` in row-major order. -/
def normRaw (v : List GInt) (dA dB : ℕ) : PInt :=
  psum dA fun i => psum dB fun j =>
    (GInt.mul (GInt.conj (vget v (i * dB + j))) (vget v (i * dB + j))).1

/-- The unnormalized question weight of the description on `(x, y)`, with the point mass on
`(0, 0)` when the total weight vanishes, as in `GameData.toGame`. -/
def wt (g : GameData) (x y : ℕ) : ℕ :=
  if g.totalWeight = 0 then (if x = 0 ∧ y = 0 then 1 else 0) else g.questionWeight x y

/-- The normalizing weight: `1` when the total weight vanishes. -/
def W (g : GameData) : ℕ := if g.totalWeight = 0 then 1 else g.totalWeight

/-- The decision predicate of the description, on naturals. -/
def Draw (g : GameData) (x y a b : ℕ) : Bool :=
  if x = y ∧ a ≠ b then false else decide ((x, y, a, b) ∈ g.acc)

/-- `∑_{x, y} wt(x, y) ∑_{a, b} D(x, y, a, b) · re ⟨v, (A^x_a ⊗ B^y_b) v⟩`. -/
def numer (g : GameData) (r : RawStrategy) : PInt :=
  psum (g.nX + 1) fun x => psum (g.nX + 1) fun y =>
    PInt.mul (PInt.ofNat (wt g x y)) (psum (g.nA + 1) fun a => psum (g.nA + 1) fun b =>
      if Draw g x y a b then (quadRaw (r.matA x a) (r.matB y b) r.dA r.dB r.v).1 else PInt.zero)

/-- `p / q < value`, cleared of denominators: `p · W · k² · ⟨v, v⟩ < q · numer`; for `q = 0`,
where `p / q = 0`, the test is `0 < numer`. -/
def ValueTest (g : GameData) (p q : ℕ) (r : RawStrategy) : Prop :=
  (q = 0 ∧ PInt.Lt' PInt.zero (numer g r)) ∨
    (q ≠ 0 ∧ PInt.Lt' (PInt.mul (PInt.ofNat (p * W g * (r.k * r.k))) (normRaw r.v r.dA r.dB))
      (PInt.mul (PInt.ofNat q) (numer g r)))

/-- The candidate `r` certifies `p / q < val*(G_g)`: positive denominator, projective
measurements on both sides, a nonzero state, and the value test. -/
def Check (g : GameData) (p q : ℕ) (r : RawStrategy) : Prop :=
  0 < r.k ∧ (∀ x < g.nX + 1, IsPVMRaw (r.QA.getD x []) g.nA r.dA r.k) ∧
    (∀ y < g.nX + 1, IsPVMRaw (r.QB.getD y []) g.nA r.dB r.k) ∧
    (∃ i < r.dA, ∃ j < r.dB, ¬ GInt.Eq' (vget r.v (i * r.dB + j)) GInt.zero) ∧ ValueTest g p q r

instance (M : GMat) (d : ℕ) : Decidable (IsHermRaw M d) := by unfold IsHermRaw; infer_instance
instance (M : GMat) (d k : ℕ) : Decidable (IsIdemRaw M d k) := by unfold IsIdemRaw; infer_instance
instance (Ms : List GMat) (nA d k : ℕ) : Decidable (IsSumRaw Ms nA d k) := by
  unfold IsSumRaw; infer_instance
instance (Ms : List GMat) (nA d k : ℕ) : Decidable (IsPVMRaw Ms nA d k) := by
  unfold IsPVMRaw; infer_instance
instance (g : GameData) (p q : ℕ) (r : RawStrategy) : Decidable (ValueTest g p q r) := by
  unfold ValueTest; infer_instance
instance (g : GameData) (p q : ℕ) (r : RawStrategy) : Decidable (Check g p q r) := by
  unfold Check; infer_instance

end MIPRE.ValueApprox

end

/- MIPRE.Foundations.ValueApprox.RawSemantics -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The certificate check is correct

`MIPRE.ValueApprox.check_iff_interp`: `Check g p q r` holds iff the exact strategy `interp r`
denoted by the raw candidate is valid for the game `g.game` and has value greater than `p / q`.
Together with the soundness and density of exact strategies
(`MIPRE.Foundations.ValueApprox.Strategy`) this gives `exists_check_iff`: some raw candidate passes
the check iff `p / q < val*(G_g)` — the semantic content of the semidecision procedure of
`lem:value-lower-approx`.

The proof reads each clause of `Check` as the corresponding statement about `interp r`, with
`k ≠ 0`: the Hermitian, idempotence and completeness tests as the projective-measurement axioms of
`mat M d k = (M i j / k)`, the state test as `u ≠ 0`, and the value test as `p / q < value`, the
value being `numer / (W · k² · ⟨v, v⟩)`. The converse direction of `exists_check_iff` needs a raw
candidate denoting a given valid Gaussian-rational exact strategy, which
`exists_rawStrategy_interp_eq` builds from a common denominator of its entries.
-/

namespace MIPRE.ValueApprox

open HaltingGameValue (GameData)
open Matrix WithLp
open scoped Kronecker ComplexOrder

/-! ## Sums -/

theorem toC_gsum_fin (n : ℕ) (f : ℕ → GInt) : (gsum n f).toC = ∑ i : Fin n, (f i).toC := by
  rw [toC_gsum, Finset.sum_range]

theorem toInt_psum_fin (n : ℕ) (f : ℕ → PInt) : (psum n f).toInt = ∑ i : Fin n, (f i).toInt := by
  rw [toInt_psum, Finset.sum_range]

/-! ## Matrices -/

/-- The `d × d` complex matrix with entries `M i j / k`. -/
noncomputable def mat (M : GMat) (d k : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => (entry M i j).toC / k

variable {M : GMat} {d k : ℕ}

theorem isHermRaw_iff (hk : k ≠ 0) : IsHermRaw M d ↔ (mat M d k)ᴴ = mat M d k := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  constructor
  · intro h
    ext i j
    have := GInt.eq'_iff.mp (h i i.2 j j.2)
    rw [conjTranspose_apply, mat, Matrix.of_apply, Matrix.of_apply, star_div₀, star_natCast,
      this, GInt.toC_conj]
  · intro h i hi j hj
    have := congrFun (congrFun h ⟨i, hi⟩) ⟨j, hj⟩
    rw [conjTranspose_apply, mat, Matrix.of_apply, Matrix.of_apply, star_div₀, star_natCast,
      div_left_inj' hk'] at this
    rw [GInt.eq'_iff, GInt.toC_conj, this]

/-- `a / k² = e / k ↔ a = k e` for `k ≠ 0`. -/
theorem div_sq_eq_div_iff {a e k : ℂ} (hk : k ≠ 0) : a / k ^ 2 = e / k ↔ a = k * e := by
  rw [div_eq_iff (pow_ne_zero 2 hk)]
  constructor
  · intro h
    rw [h]
    field_simp
  · intro h
    rw [h]
    field_simp

theorem mat_mul_mat_apply (i j : Fin d) :
    (mat M d k * mat M d k) i j =
      (∑ l : Fin d, (entry M i l).toC * (entry M l j).toC) / (k : ℂ) ^ 2 := by
  simp only [Matrix.mul_apply, mat, Matrix.of_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem isIdemRaw_iff (hk : k ≠ 0) : IsIdemRaw M d k ↔ mat M d k * mat M d k = mat M d k := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have key : ∀ i j : Fin d,
      GInt.Eq' (gsum d fun l => GInt.mul (entry M i l) (entry M l j))
        (GInt.mul (GInt.ofNat k) (entry M i j)) ↔
      (mat M d k * mat M d k) i j = mat M d k i j := by
    intro i j
    rw [GInt.eq'_iff, toC_gsum_fin, GInt.toC_mul, GInt.toC_ofNat, mat_mul_mat_apply]
    simp only [GInt.toC_mul, mat, Matrix.of_apply]
    exact (div_sq_eq_div_iff hk').symm
  constructor
  · intro h
    ext i j
    exact (key i j).mp (h i i.2 j j.2)
  · intro h i hi j hj
    exact (key ⟨i, hi⟩ ⟨j, hj⟩).mpr (congrFun (congrFun h _) _)

theorem isSumRaw_iff {Ms : List GMat} {nA : ℕ} (hk : k ≠ 0) :
    IsSumRaw Ms nA d k ↔ ∑ a : Fin (nA + 1), mat (Ms.getD a []) d k = 1 := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have key : ∀ i j : Fin d,
      GInt.Eq' (gsum (nA + 1) fun a => entry (Ms.getD a []) i j)
        (if (i : ℕ) = j then GInt.ofNat k else GInt.zero) ↔
      (∑ a : Fin (nA + 1), mat (Ms.getD a []) d k) i j = (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
    intro i j
    rw [GInt.eq'_iff, toC_gsum_fin, Matrix.sum_apply, Matrix.one_apply, apply_ite GInt.toC,
      GInt.toC_ofNat, GInt.toC_zero]
    simp only [mat, Matrix.of_apply, ← Finset.sum_div, Fin.ext_iff]
    rw [div_eq_iff hk']
    split_ifs <;> simp
  constructor
  · intro h
    ext i j
    exact (key i j).mp (h i i.2 j j.2)
  · intro h i hi j hj
    exact (key ⟨i, hi⟩ ⟨j, hj⟩).mpr (congrFun (congrFun h _) _)

theorem isPVMRaw_iff {Ms : List GMat} {nA : ℕ} (hk : k ≠ 0) :
    IsPVMRaw Ms nA d k ↔ IsPVM fun a : Fin (nA + 1) => mat (Ms.getD a []) d k := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun a => (isHermRaw_iff hk).mp (h₁ a a.2).1, fun a => (isIdemRaw_iff hk).mp (h₁ a a.2).2,
      (isSumRaw_iff hk).mp h₂⟩
  · intro h
    refine ⟨fun a ha => ⟨(isHermRaw_iff hk).mpr (h.conjTranspose_eq ⟨a, ha⟩),
      (isIdemRaw_iff hk).mpr (h.mul_self ⟨a, ha⟩)⟩, (isSumRaw_iff hk).mpr h.sum_eq_one⟩

/-! ## The state and the Born terms -/

section State

variable (dA dB : ℕ) (v : List GInt)

/-- The state denoted by `v`, `(i, j) ↦ v (i * dB + j) / k`. -/
noncomputable def vec (k : ℕ) : Fin dA × Fin dB → ℂ :=
  fun p => (vget v (p.1 * dB + p.2)).toC / k

theorem vec_ne_zero_iff (hk : k ≠ 0) :
    vec dA dB v k ≠ 0 ↔ ∃ i < dA, ∃ j < dB, ¬ GInt.Eq' (vget v (i * dB + j)) GInt.zero := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  simp only [GInt.eq'_iff, GInt.toC_zero, Ne, funext_iff, Pi.zero_apply, vec, div_eq_zero_iff, hk',
    or_false, Prod.forall, not_forall]
  constructor
  · rintro ⟨i, j, h⟩
    exact ⟨i, i.2, j, j.2, h⟩
  · rintro ⟨i, hi, j, hj, h⟩
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩, h⟩

theorem dotProduct_vec_self (hk : k ≠ 0) :
    star (vec dA dB v k) ⬝ᵥ vec dA dB v k =
      ((gsum dA fun i => gsum dB fun j =>
        GInt.mul (GInt.conj (vget v (i * dB + j))) (vget v (i * dB + j))).toC) / (k : ℂ) ^ 2 := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, vec, toC_gsum_fin, GInt.toC_mul,
    GInt.toC_conj, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [star_div₀, star_natCast]
  field_simp

theorem re_dotProduct_vec_self (hk : k ≠ 0) :
    (star (vec dA dB v k) ⬝ᵥ vec dA dB v k).re = ((normRaw v dA dB).toInt : ℝ) / (k : ℝ) ^ 2 := by
  rw [dotProduct_vec_self dA dB v hk]
  have : ((k : ℂ) ^ 2) = (((k : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.div_ofReal_re, normRaw]
  congr 1
  rw [toInt_psum_fin, toC_gsum_fin, Complex.re_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toInt_psum_fin, toC_gsum_fin, Complex.re_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [GInt.re_toC]

theorem dotProduct_kronecker_vec (A B : GMat) (hk : k ≠ 0) :
    star (vec dA dB v k) ⬝ᵥ ((mat A dA k ⊗ₖ mat B dB k) *ᵥ vec dA dB v k) =
      (quadRaw A B dA dB v).toC / (k : ℂ) ^ 4 := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  simp only [dotProduct, mulVec, kroneckerMap_apply, Fintype.sum_prod_type, Pi.star_apply, vec,
    mat, Matrix.of_apply, quadRaw, toC_gsum_fin, GInt.toC_mul, GInt.toC_conj, Finset.mul_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun l _ => ?_
  rw [star_div₀, star_natCast]
  field_simp

theorem re_dotProduct_kronecker_vec (A B : GMat) (hk : k ≠ 0) :
    (star (vec dA dB v k) ⬝ᵥ ((mat A dA k ⊗ₖ mat B dB k) *ᵥ vec dA dB v k)).re =
      ((quadRaw A B dA dB v).1.toInt : ℝ) / (k : ℝ) ^ 4 := by
  rw [dotProduct_kronecker_vec dA dB v A B hk]
  have : ((k : ℂ) ^ 4) = (((k : ℝ) ^ 4 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.div_ofReal_re, GInt.re_toC]

end State

/-! ## The interpretation -/

namespace RawStrategy

variable (nX nA : ℕ) (r : RawStrategy)

end RawStrategy

end MIPRE.ValueApprox

/-! ## The game -/

namespace HaltingGameValue.GameData

open MIPRE.ValueApprox

variable (g : GameData)

theorem one_le_W : 1 ≤ W g := by
  unfold W
  split_ifs with h
  · exact le_rfl
  · exact Nat.one_le_iff_ne_zero.mpr h

theorem game_μ_eq (x y : Fin (g.nX + 1)) : g.game.μ x y = (wt g x y : ℝ) / (W g : ℝ) := by
  rw [game_μ, wt, W]
  by_cases h : g.totalWeight = 0
  · have hx : x = 0 ↔ (x : ℕ) = 0 := by rw [Fin.ext_iff, Fin.val_zero]
    have hy : y = 0 ↔ (y : ℕ) = 0 := by rw [Fin.ext_iff, Fin.val_zero]
    simp only [h, if_true, hx, hy]
    split_ifs <;> simp
  · simp only [h, if_false]

theorem game_D_eq (x y : Fin (g.nX + 1)) (a b : Fin (g.nA + 1)) :
    g.game.D x y a b = Draw g x y a b := by
  rw [game_D, Draw]
  simp [Fin.ext_iff]

end HaltingGameValue.GameData

namespace MIPRE.ValueApprox

open HaltingGameValue (GameData)
open Matrix WithLp
open scoped Kronecker ComplexOrder

/-! ## The value -/

theorem toInt_numer (g : GameData) (r : RawStrategy) :
    ((numer g r).toInt : ℝ) = ∑ x : Fin (g.nX + 1), ∑ y : Fin (g.nX + 1), (wt g x y : ℝ) *
      ∑ a : Fin (g.nA + 1), ∑ b : Fin (g.nA + 1),
        (if Draw g x y a b then ((quadRaw (r.matA x a) (r.matB y b) r.dA r.dB r.v).1.toInt : ℝ)
          else 0) := by
  rw [numer, toInt_psum_fin, Int.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [toInt_psum_fin, Int.cast_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [PInt.toInt_mul, PInt.toInt_ofNat, Int.cast_mul, Int.cast_natCast, toInt_psum_fin,
    Int.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [toInt_psum_fin, Int.cast_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

theorem interp_bornValue (g : GameData) (r : RawStrategy) (hk : r.k ≠ 0) :
    bornValue g.game (fun x a => mat (r.matA x a) r.dA r.k)
      (fun y b => mat (r.matB y b) r.dB r.k) (vec r.dA r.dB r.v r.k) =
      ((numer g r).toInt : ℝ) / ((W g : ℝ) * (r.k : ℝ) ^ 4) := by
  rw [bornValue, toInt_numer]
  simp only [re_dotProduct_kronecker_vec _ _ _ _ _ hk, g.game_μ_eq, g.game_D_eq]
  have hW : (W g : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp g.one_le_W)
  have hk' : (r.k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [eq_div_iff (mul_ne_zero hW (pow_ne_zero 4 hk'))]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · field_simp
  · simp

theorem interp_value (g : GameData) (r : RawStrategy) (hk : r.k ≠ 0) :
    (r.interp g.nX g.nA).value g.game =
      ((numer g r).toInt : ℝ) /
        ((W g : ℝ) * (r.k : ℝ) ^ 2 * ((normRaw r.v r.dA r.dB).toInt : ℝ)) := by
  have hk' : (r.k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  show bornValue g.game (fun x a => mat (r.matA x a) r.dA r.k)
      (fun y b => mat (r.matB y b) r.dB r.k) (vec r.dA r.dB r.v r.k) /
      (star (vec r.dA r.dB r.v r.k) ⬝ᵥ vec r.dA r.dB r.v r.k).re = _
  rw [interp_bornValue g r hk, re_dotProduct_vec_self _ _ _ hk, div_div_eq_mul_div,
    div_mul_eq_mul_div, div_div]
  have h : (W g : ℝ) * (r.k : ℝ) ^ 4 * ((normRaw r.v r.dA r.dB).toInt : ℝ) =
      (W g : ℝ) * (r.k : ℝ) ^ 2 * ((normRaw r.v r.dA r.dB).toInt : ℝ) * (r.k : ℝ) ^ 2 := by ring
  rw [h, mul_div_mul_right _ _ (pow_ne_zero 2 hk')]

theorem normRaw_pos {dA dB : ℕ} {v : List GInt} {k : ℕ} (hk : k ≠ 0) (hv : vec dA dB v k ≠ 0) :
    0 < (normRaw v dA dB).toInt := by
  have h := re_dotProduct_vec_self dA dB v hk
  have hpos : 0 < (star (vec dA dB v k) ⬝ᵥ vec dA dB v k).re := by
    have h1 : 0 ≤ star (vec dA dB v k) ⬝ᵥ vec dA dB v k := dotProduct_star_self_nonneg _
    have h2 : star (vec dA dB v k) ⬝ᵥ vec dA dB v k ≠ 0 := by
      rwa [Ne, dotProduct_star_self_eq_zero]
    rcases (Complex.nonneg_iff.mp h1) with ⟨hre, him⟩
    rcases hre.lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd (Complex.ext heq.symm him.symm) h2
  rw [h] at hpos
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have := (div_pos_iff_of_pos_right hk2).mp hpos
  exact_mod_cast this

theorem valueTest_iff (g : GameData) (p q : ℕ) (r : RawStrategy) (hk : r.k ≠ 0)
    (hv : vec r.dA r.dB r.v r.k ≠ 0) :
    ValueTest g p q r ↔ (p : ℝ) / q < (r.interp g.nX g.nA).value g.game := by
  rw [interp_value g r hk]
  have hS := normRaw_pos hk hv
  have hS' : (0 : ℝ) < ((normRaw r.v r.dA r.dB).toInt : ℝ) := by exact_mod_cast hS
  have hW : (0 : ℝ) < (W g : ℝ) := by exact_mod_cast g.one_le_W
  have hk' : (0 : ℝ) < (r.k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hD : (0 : ℝ) < (W g : ℝ) * (r.k : ℝ) ^ 2 * ((normRaw r.v r.dA r.dB).toInt : ℝ) := by
    positivity
  rw [ValueTest]
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false, Nat.cast_zero, div_zero]
    rw [PInt.lt'_iff, PInt.toInt_zero, lt_div_iff₀ hD, zero_mul]
    exact_mod_cast Iff.rfl
  · have hq' : q ≠ 0 := hq.ne'
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    simp only [hq', false_and, ne_eq, not_false_eq_true, true_and, false_or]
    rw [PInt.lt'_iff, PInt.toInt_mul, PInt.toInt_mul, PInt.toInt_ofNat, PInt.toInt_ofNat,
      lt_div_iff₀ hD, div_mul_eq_mul_div, div_lt_iff₀ hqR]
    push_cast
    constructor
    · intro h
      have h' : ((p : ℝ) * (W g : ℝ) * ((r.k : ℝ) * (r.k : ℝ))) *
          ((normRaw r.v r.dA r.dB).toInt : ℝ) < (q : ℝ) * ((numer g r).toInt : ℝ) := by
        exact_mod_cast h
      linear_combination h'
    · intro h
      have h' : ((p : ℝ) * (W g : ℝ) * ((r.k : ℝ) * (r.k : ℝ))) *
          ((normRaw r.v r.dA r.dB).toInt : ℝ) < (q : ℝ) * ((numer g r).toInt : ℝ) := by
        linear_combination h
      exact_mod_cast h'

/-! ## The check is correct -/

theorem check_iff_interp (g : GameData) (p q : ℕ) (r : RawStrategy) :
    Check g p q r ↔
      (r.interp g.nX g.nA).IsValid ∧ (p : ℝ) / q < (r.interp g.nX g.nA).value g.game := by
  constructor
  · rintro ⟨hk, hA, hB, hv, hval⟩
    have hk' : r.k ≠ 0 := hk.ne'
    have hu : vec r.dA r.dB r.v r.k ≠ 0 := (vec_ne_zero_iff _ _ _ hk').mpr hv
    refine ⟨⟨fun x => (isPVMRaw_iff hk').mp (hA x x.2), fun y => (isPVMRaw_iff hk').mp (hB y y.2),
      hu⟩, (valueTest_iff g p q r hk' hu).mp hval⟩
  · rintro ⟨hval, hlt⟩
    have hk' : r.k ≠ 0 := by
      intro hk
      apply hval.u_ne_zero
      funext p
      simp [RawStrategy.interp, hk]
    have hu : vec r.dA r.dB r.v r.k ≠ 0 := hval.u_ne_zero
    exact ⟨Nat.pos_of_ne_zero hk', fun x hx => (isPVMRaw_iff hk').mpr (hval.isPVM_A ⟨x, hx⟩),
      fun y hy => (isPVMRaw_iff hk').mpr (hval.isPVM_B ⟨y, hy⟩), (vec_ne_zero_iff _ _ _ hk').mp hu,
      (valueTest_iff g p q r hk' hu).mpr hlt⟩

end MIPRE.ValueApprox

end

/- MIPRE.Foundations.ValueApprox.RawComplete -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Every Gaussian-rational exact strategy is a raw candidate

`MIPRE.ValueApprox.exists_rawStrategy_interp_eq`: an exact strategy whose entries lie in `ℚ(i)`
is `interp r` for some raw candidate `r` — clear a common denominator `k` of the finitely many
entries (`exists_common_den`) and list the numerators. With the correctness of the check
(`check_iff_interp`) and the density and soundness of exact strategies (`lt_quantumValue_iff`),
this gives `exists_check_iff`: some raw candidate passes `Check g p q` iff `p / q < val*(G_g)`.
-/

namespace MIPRE.ValueApprox

open HaltingGameValue (GameData)
open Matrix

/-! ## A common denominator -/

theorem natCast_mul_ratCast_den (a : ℚ) : ((a.den : ℕ) : ℂ) * (a : ℂ) = (a.num : ℂ) := by
  have h := congrArg (Rat.cast : ℚ → ℂ) (Rat.mul_den_eq_num a)
  push_cast at h
  rw [mul_comm]
  exact h

/-- Finitely many Gaussian rationals have a common denominator: some `k ≥ 1` with `k z ∈ ℤ[i]`
for all of them. -/
theorem exists_common_den (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ GaussianRat) :
    ∃ k : ℕ, 0 < k ∧ ∀ z ∈ s, ∃ w : GInt, (k : ℂ) * z = w.toC := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun z hz => absurd hz (Finset.notMem_empty z)⟩
  | insert z s hz ih =>
    obtain ⟨k₀, hk₀, hw⟩ := ih fun z' hz' => hs z' (Finset.mem_insert_of_mem hz')
    obtain ⟨a, b, rfl⟩ := GaussianRat.mem_iff_exists_eq.mp (hs z (Finset.mem_insert_self z s))
    refine ⟨k₀ * (a.den * b.den), by positivity, fun z' hz' => ?_⟩
    rcases Finset.mem_insert.mp hz' with rfl | hz'
    · refine ⟨GInt.ofInt (k₀ * b.den * a.num) (k₀ * a.den * b.num), ?_⟩
      rw [GInt.toC_ofInt]
      have ha := natCast_mul_ratCast_den a
      have hb := natCast_mul_ratCast_den b
      push_cast
      linear_combination ((k₀ : ℂ) * b.den) * ha + ((k₀ : ℂ) * a.den) * Complex.I * hb
    · obtain ⟨w, hw'⟩ := hw z' hz'
      refine ⟨GInt.mul (GInt.ofNat (a.den * b.den)) w, ?_⟩
      rw [GInt.toC_mul, GInt.toC_ofNat, ← hw']
      push_cast
      ring

/-! ## Reading off numerators -/

/-- `(List.ofFn f).getD i d = f i` for `i : Fin n`. -/
theorem getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) (d : α) :
    (List.ofFn f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_ofFn]

section Construction

variable {nX nA : ℕ}

/-- Every exact strategy with Gaussian-rational entries is denoted by a raw candidate. -/
theorem exists_rawStrategy_interp_eq
    (c : ExactStrategy (Fin (nX + 1)) (Fin (nX + 1)) (Fin (nA + 1)) (Fin (nA + 1)))
    (hc : c.EntriesIn GaussianRat) : ∃ r : RawStrategy, r.interp nX nA = c := by
  classical
  obtain ⟨dA, dB, PA, PB, u⟩ := c
  obtain ⟨hPA, hPB, hu⟩ := hc
  -- the finite set of entries
  set s : Finset ℂ :=
    (Finset.univ.image fun q : Fin (nX + 1) × Fin (nA + 1) × Fin dA × Fin dA =>
        PA q.1 q.2.1 q.2.2.1 q.2.2.2) ∪
      (Finset.univ.image fun q : Fin (nX + 1) × Fin (nA + 1) × Fin dB × Fin dB =>
        PB q.1 q.2.1 q.2.2.1 q.2.2.2) ∪
      Finset.univ.image u with hs_def
  have hs : ∀ z ∈ s, z ∈ GaussianRat := by
    intro z hz
    simp only [hs_def, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
    rcases hz with (⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨p, rfl⟩
    · exact hPA _ _ _ _
    · exact hPB _ _ _ _
    · exact hu p
  obtain ⟨k, hk, hw⟩ := exists_common_den s hs
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  -- the numerator of an entry
  let num : ℂ → GInt := fun z =>
    if h : ∃ w : GInt, (k : ℂ) * z = w.toC then Classical.choose h else GInt.zero
  have hnum : ∀ z ∈ s, (num z).toC = k * z := by
    intro z hz
    have h := hw z hz
    simp only [num, dif_pos h]
    exact (Classical.choose_spec h).symm
  have hnum' : ∀ z ∈ s, (num z).toC / k = z := fun z hz => by
    rw [hnum z hz, mul_div_cancel_left₀ _ hk']
  -- the raw candidate
  let r : RawStrategy :=
    { k := k
      dA := dA
      dB := dB
      QA := List.ofFn fun x => List.ofFn fun a => List.ofFn fun i => List.ofFn fun j =>
        num (PA x a i j)
      QB := List.ofFn fun y => List.ofFn fun b => List.ofFn fun i => List.ofFn fun j =>
        num (PB y b i j)
      v := List.ofFn fun idx : Fin (dA * dB) => num (u (finProdFinEquiv.symm idx)) }
  refine ⟨r, ?_⟩
  have hmatA : ∀ (x : Fin (nX + 1)) (a : Fin (nA + 1)) (i j : Fin dA),
      entry (r.matA x a) i j = num (PA x a i j) := by
    intro x a i j
    simp only [r, RawStrategy.matA, entry, getD_ofFn]
  have hmatB : ∀ (y : Fin (nX + 1)) (b : Fin (nA + 1)) (i j : Fin dB),
      entry (r.matB y b) i j = num (PB y b i j) := by
    intro y b i j
    simp only [r, RawStrategy.matB, entry, getD_ofFn]
  have hvec : ∀ p : Fin dA × Fin dB, vget r.v (p.1 * dB + p.2) = num (u p) := by
    intro p
    have hidx : (p.1 : ℕ) * dB + p.2 = (finProdFinEquiv p : ℕ) := by
      simp only [finProdFinEquiv_apply_val]
      ring
    simp only [r, vget, hidx]
    rw [getD_ofFn _ (finProdFinEquiv p), Equiv.symm_apply_apply]
  have memA : ∀ (x : Fin (nX + 1)) (a : Fin (nA + 1)) (i j : Fin dA), PA x a i j ∈ s := by
    intro x a i j
    simp only [hs_def, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl ⟨(x, a, i, j), rfl⟩)
  have memB : ∀ (y : Fin (nX + 1)) (b : Fin (nA + 1)) (i j : Fin dB), PB y b i j ∈ s := by
    intro y b i j
    simp only [hs_def, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inr ⟨(y, b, i, j), rfl⟩)
  have memu : ∀ p : Fin dA × Fin dB, u p ∈ s := by
    intro p
    simp only [hs_def, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr ⟨p, rfl⟩
  -- the structures agree field by field
  show (⟨dA, dB, fun x a => Matrix.of fun i j => (entry (r.matA x a) i j).toC / k,
    fun y b => Matrix.of fun i j => (entry (r.matB y b) i j).toC / k,
    fun p => (vget r.v (p.1 * dB + p.2)).toC / k⟩ :
      ExactStrategy (Fin (nX + 1)) (Fin (nX + 1)) (Fin (nA + 1)) (Fin (nA + 1))) =
    ⟨dA, dB, PA, PB, u⟩
  congr 1
  · funext x a
    ext i j
    rw [Matrix.of_apply, hmatA, hnum' _ (memA x a i j)]
  · funext y b
    ext i j
    rw [Matrix.of_apply, hmatB, hnum' _ (memB y b i j)]
  · funext p
    rw [hvec, hnum' _ (memu p)]

end Construction

/-! ## The semidecision procedure is correct -/

/-- Some raw candidate passes the check iff the quantum value of the described game exceeds
`p / q`. -/
theorem exists_check_iff (g : GameData) (p q : ℕ) :
    (∃ r : RawStrategy, Check g p q r) ↔ (p : ℝ) / q < quantumValue g.game := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨hval, hlt⟩ := (check_iff_interp g p q r).mp hr
    exact hlt.trans_le (ExactStrategy.value_le_quantumValue _ g.game hval)
  · intro h
    obtain ⟨c, hc, hcK, hlt⟩ := (lt_quantumValue_iff g.game _).mp h
    obtain ⟨r, hr⟩ := exists_rawStrategy_interp_eq c hcK
    refine ⟨r, (check_iff_interp g p q r).mpr ?_⟩
    rw [hr]
    exact ⟨hc, hlt⟩

end MIPRE.ValueApprox

end


