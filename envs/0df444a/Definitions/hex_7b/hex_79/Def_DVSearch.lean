-- Prove2me | Definitions.hex_7b.hex_79.Def_DVSearch
-- name    : DVSearch
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T03:09:49.907822+00:00
-- url     : https://prove2.me/theorems/7b79968d-bcea-5cec-8868-285afaf66d96
-- title:
--   Effective certification of a channel pair
-- statement:
--   Polynomial residuals encode matrix products, positivity and output constraints. Finite grids certify strict short-block bounds. Combining the short and long tests gives a computable witness relation, and the reference channel and selected channel meet the rate bounds whenever it holds.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include Delayed.Proof.RootBox, Delayed.Proof.RootTest, Delayed.Proof.StrictOutput, Delayed.Proof.ShortGap.

import Definitions.hex_11.hex_e2.Def_DVLabels
import Definitions.hex_7b.hex_e2.Def_DVTests
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.List.GetD
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.LinearAlgebra.Matrix.Trace

section

/- Delayed.Proof.RootBox -/
/-!
# Bounded Gram factors for states and their positive roots

The trace of the power bounds each eigenvalue of the root by one. Scaling the
columns of an eigenbasis by the square roots gives a factor in the unit box.
-/

open Nonadditivity Nonadditivity.Entropy
open scoped Matrix ComplexOrder

namespace Delayed.Proof

variable {d : Type} [Fintype d] [DecidableEq d]

theorem root_box (ρ : DensityMatrix d) (Y : Matrix d d ℂ) {s : ℕ} (hs : 0 < s)
    (hY : Y.PosSemidef) (hpow : Y ^ s = ρ.matrix) :
    ∃ B : Matrix d d ℂ, B * Bᴴ = Y ∧ ∀ i j, ‖B i j‖ ≤ 1 := by
  let U := hY.isHermitian.eigenvectorUnitary
  let a := hY.isHermitian.eigenvalues
  let v (i : d) : ℂ := Real.sqrt (a i)
  have hnon (i : d) : 0 ≤ a i := hY.eigenvalues_nonneg i
  have mass : (∑ i, a i ^ s) = 1 := by
    rw [show (∑ i, a i ^ s) = (Y ^ s).trace.re from
      (HaarMomentTail.trace_pow_re_eq_sum Y hY.isHermitian s).symm,
      hpow, ρ.normalized, Complex.one_re]
  have bound (i : d) : a i ≤ 1 :=
    (pow_le_one_iff_of_nonneg (hnon i) hs.ne').mp
      ((Finset.single_le_sum (f := fun j => a j ^ s) (fun j _ => pow_nonneg (hnon j) s)
        (Finset.mem_univ i)).trans_eq mass)
  refine ⟨(U : Matrix d d ℂ) * Matrix.diagonal v, ?_, ?_⟩
  · have hd : Matrix.diagonal v * (Matrix.diagonal v)ᴴ =
        Matrix.diagonal (fun i => (a i : ℂ)) := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      simp [v, ← Complex.ofReal_mul, Real.mul_self_sqrt (hnon i)]
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc (U : Matrix d d ℂ) (Matrix.diagonal v), hd]
    have h := hY.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h.symm
  · intro i j
    rw [Matrix.mul_diagonal, norm_mul]
    have hu : ‖(U : Matrix d d ℂ) i j‖ ≤ 1 := entry_norm_bound_of_unitary U.2 i j
    apply (mul_le_of_le_one_left (norm_nonneg _) hu).trans
    dsimp only [v]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt (bound j)).trans_eq Real.sqrt_one

theorem density_box (ρ : DensityMatrix d) :
    ∃ A : Matrix d d ℂ, A * Aᴴ = ρ.matrix ∧ ∀ i j, ‖A i j‖ ≤ 1 :=
  root_box ρ ρ.matrix (s := 1) zero_lt_one ρ.positive (pow_one _)

end Delayed.Proof

end

section

/- Delayed.Proof.RootTest -/
/-!
# Eliminating a fractional entropy comparison

For the decision test in v11, lines 725–737, a failed lower bound has a
matrix witness. Its only powers are natural powers. This step does not
presuppose a decision procedure for the resulting feasibility problem.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Entropy Nonadditivity.Channels
open scoped ComplexOrder MatrixOrder NNReal Matrix.Norms.L2Operator

namespace Delayed.Proof

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem exists_psd_root (ρ : DensityMatrix ι) {p : ℕ} (hp : 0 < p) :
    ∃ Y : Matrix ι ι ℂ, Y.PosSemidef ∧ Y ^ p = ρ.matrix := by
  have hρ := Matrix.nonneg_iff_posSemidef.mpr ρ.positive
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  refine ⟨ρ.matrix ^ (p : ℝ)⁻¹, Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg, ?_⟩
  rw [← CFC.rpow_natCast _ p CFC.rpow_nonneg,
    CFC.rpow_rpow_of_exponent_nonneg _ _ _ (inv_nonneg.mpr hp'.le) hp'.le hρ,
    inv_mul_cancel₀ hp'.ne', CFC.rpow_one _ hρ]

private theorem power_sum_of_root (ρ : DensityMatrix ι) {p : ℕ} (hp : 0 < p)
    {Y : Matrix ι ι ℂ} (hY : Y.PosSemidef) (hpow : Y ^ p = ρ.matrix) :
    (∑ i, ρ.weights i ^ (1 + (p : ℝ)⁻¹)) = (Y ^ (p + 1)).trace.re := by
  have hy := Matrix.nonneg_iff_posSemidef.mpr hY
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have he := CFC.rpow_rpow_of_exponent_nonneg Y (p : ℝ) (1 + (p : ℝ)⁻¹)
    hp'.le (by positivity) hy
  rw [CFC.rpow_natCast _ _ hy, hpow, mul_add, mul_one, mul_inv_cancel₀ hp'.ne',
    ← Nat.cast_succ, CFC.rpow_natCast _ _ hy] at he
  unfold DensityMatrix.weights
  rw [← QIT.psdTracePower_eq_sum_eigenvalues_rpow ρ.matrix ρ.positive, QIT.psdTracePower_eq]
  exact congrArg (fun A : Matrix ι ι ℂ => A.trace.re) he

private theorem entropy_test_scalar (x : ℝ) (hx : 0 < x) (p b : ℕ) :
    Scalar.log2 x / (1 - (1 + (p : ℝ)⁻¹)) < b ↔ ((2 : ℝ) ^ b)⁻¹ < x ^ p := by
  have he : Scalar.log2 x / (1 - (1 + (p : ℝ)⁻¹)) =
      -((p : ℝ) * Real.log x) / Real.log 2 := by
    rw [show 1 - (1 + (p : ℝ)⁻¹) = -(p : ℝ)⁻¹ by ring, div_neg, div_inv_eq_mul]
    unfold Scalar.log2
    ring
  rw [he, div_lt_iff₀ Scalar.log_two_pos,
    ← Real.log_lt_log_iff (by positivity : 0 < ((2 : ℝ) ^ b)⁻¹) (pow_pos hx p),
    Real.log_inv, Real.log_pow, Real.log_pow]
  constructor <;> intro h <;> linarith only [h]

/-- An exact certificate for a strict violation of the order-(1 + 1/p) bound. -/
theorem renyi_lt_iff_root (ρ : DensityMatrix ι) {p : ℕ} (hp : 0 < p) (b : ℕ) :
    renyiBits (1 + (p : ℝ≥0)⁻¹) ρ < b ↔
      ∃ Y : Matrix ι ι ℂ, Y.PosSemidef ∧ Y ^ p = ρ.matrix ∧
        ((2 : ℝ) ^ b)⁻¹ < (Y ^ (p + 1)).trace.re ^ p := by
  have ha : (1 : ℝ≥0) < 1 + (p : ℝ≥0)⁻¹ := lt_add_of_pos_right _ (by positivity)
  simp only [renyiBits, if_neg (zero_lt_one.trans ha).ne', if_neg ha.ne',
    NNReal.coe_add, NNReal.coe_one, NNReal.coe_inv, NNReal.coe_natCast]
  rw [entropy_test_scalar _ (state_power_sum_pos ρ _) p]
  constructor
  · intro h
    obtain ⟨Y, hY, he⟩ := exists_psd_root ρ hp
    rw [power_sum_of_root ρ hp hY he] at h
    exact ⟨Y, hY, he, h⟩
  · rintro ⟨Y, hY, he, h⟩
    rw [power_sum_of_root ρ hp hY he]
    exact h

/-- Failure of the universal output bound is existential over two matrices. -/
theorem output_bound_fails_iff {ο κ : Type} [Fintype ο] [DecidableEq ο] [Fintype κ]
    (T : KrausChannel ι ο κ) {p : ℕ} (hp : 0 < p) (b : ℕ) :
    (¬ ∀ ρ, (b : ℝ) ≤ renyiBits (1 + (p : ℝ≥0)⁻¹) (T.output ρ)) ↔
      ∃ ρ : DensityMatrix ι, ∃ Y : Matrix ο ο ℂ, Y.PosSemidef ∧ Y ^ p = T.map ρ.matrix ∧
        ((2 : ℝ) ^ b)⁻¹ < (Y ^ (p + 1)).trace.re ^ p := by
  rw [not_forall]
  exact exists_congr fun ρ => not_le.trans (renyi_lt_iff_root (T.output ρ) hp b)

private theorem entropy_test_scalar_shift (x : ℝ) (hx : 0 < x) (s a b : ℕ) :
    Scalar.log2 x / (1 - (1 + (s : ℝ)⁻¹)) ≤ (a : ℝ) - b ↔
      (2 : ℝ)^b ≤ (2 : ℝ)^a * x^s := by
  have he : Scalar.log2 x / (1 - (1 + (s : ℝ)⁻¹)) =
      -((s : ℝ) * Real.log x) / Real.log 2 := by
    rw [show 1 - (1 + (s : ℝ)⁻¹) = -(s : ℝ)⁻¹ by ring, div_neg, div_inv_eq_mul]
    unfold Scalar.log2
    ring
  rw [he, div_le_iff₀ Scalar.log_two_pos,
    ← Real.log_le_log_iff (by positivity : 0 < (2 : ℝ)^b)
      (by positivity : 0 < (2 : ℝ)^a * x^s),
    Real.log_mul (by positivity) (pow_pos hx s).ne', Real.log_pow, Real.log_pow, Real.log_pow]
  constructor <;> intro h <;> linarith only [h]

/-- A weak inequality against a signed threshold has a positive-root
witness involving only natural powers, even at equality. -/
theorem renyi_le_iff_root_shift (ρ : DensityMatrix ι) {s : ℕ} (hs : 0 < s) (a b : ℕ) :
    renyiBits (1 + (s : ℝ≥0)⁻¹) ρ ≤ (a : ℝ) - b ↔
      ∃ Y : Matrix ι ι ℂ, Y.PosSemidef ∧ Y ^ s = ρ.matrix ∧
        (2 : ℝ)^b ≤ (2 : ℝ)^a * (Y ^ (s+1)).trace.re ^ s := by
  have ha : (1 : ℝ≥0) < 1 + (s : ℝ≥0)⁻¹ := lt_add_of_pos_right _ (by positivity)
  simp only [renyiBits, if_neg (zero_lt_one.trans ha).ne', if_neg ha.ne',
    NNReal.coe_add, NNReal.coe_one, NNReal.coe_inv, NNReal.coe_natCast]
  rw [entropy_test_scalar_shift _ (state_power_sum_pos ρ _) s]
  constructor
  · intro h
    obtain ⟨Y, hY, he⟩ := exists_psd_root ρ hs
    rw [power_sum_of_root ρ hs hY he] at h
    exact ⟨Y, hY, he, h⟩
  · rintro ⟨Y, hY, he, h⟩
    rw [power_sum_of_root ρ hs hY he]
    exact h

end Delayed.Proof

end

section

/- Delayed.Proof.StrictOutput -/
/-!
# Strict output bounds as bounded matrix tests

A failed strict bound includes the equality case. Two Gram factors
represent the input state and the positive root of its output. Both
factors can be sought in the closed unit box.
-/

open Nonadditivity Nonadditivity.Entropy Nonadditivity.Channels
open scoped Matrix NNReal ComplexOrder

namespace Delayed.Proof

theorem strict_output_iff {ι ο κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
    [Fintype κ] (T : KrausChannel ι ο κ) {s : ℕ} (hs : 0 < s) (a b : ℕ) :
    (∀ ρ, (a : ℝ) - b < renyiBits (1 + (s : ℝ≥0)⁻¹) (T.output ρ)) ↔
      ¬ ∃ (A : Matrix ι ι ℂ) (B : Matrix ο ο ℂ),
        (∀ i j, ‖A i j‖ ≤ 1) ∧ (∀ i j, ‖B i j‖ ≤ 1) ∧
        (A * Aᴴ).trace = 1 ∧ (B * Bᴴ)^s = T.map (A * Aᴴ) ∧
        (2 : ℝ)^b ≤ (2 : ℝ)^a * ((B * Bᴴ)^(s+1)).trace.re ^ s := by
  constructor
  · rintro h ⟨A, B, _, _, ht, he, hw⟩
    let ρ : DensityMatrix ι := ⟨A * Aᴴ, Matrix.posSemidef_self_mul_conjTranspose A, ht⟩
    exact (h ρ).not_ge ((renyi_le_iff_root_shift (T.output ρ) hs a b).mpr
      ⟨B * Bᴴ, Matrix.posSemidef_self_mul_conjTranspose B, he, hw⟩)
  · intro h ρ
    apply lt_of_not_ge
    intro hle
    obtain ⟨Y, hy, he, hw⟩ := (renyi_le_iff_root_shift (T.output ρ) hs a b).mp hle
    obtain ⟨A, hA, ha⟩ := density_box ρ
    obtain ⟨B, hB, hb⟩ := root_box (T.output ρ) Y hs hy he
    apply h
    refine ⟨A, B, ha, hb, ?_, ?_, ?_⟩
    · rw [hA, ρ.normalized]
    · rw [hA, hB]
      exact he
    · rw [hB]
      exact hw

end Delayed.Proof

end

section

/- Delayed.Proof.ShortGap -/
/-!
# A positive gap on a real coordinate box

The residual vanishes exactly on normalized input factors and compatible
output roots. On that locus the signed value alone tests the strict
entropy threshold. Every counterexample has factors inside the box.
-/

noncomputable section
namespace Delayed.Proof

open Finset Nonadditivity Nonadditivity.Channels Nonadditivity.Entropy
open scoped Matrix NNReal ComplexOrder

def BoxMatrix {d e : Type} (X : Matrix d e ℂ) : Prop :=
  ∀ i j, |(X i j).re| ≤ 1 ∧ |(X i j).im| ≤ 1

private theorem box_of_norm {d e : Type} {X : Matrix d e ℂ} (h : ∀ i j, ‖X i j‖ ≤ 1) :
    BoxMatrix X :=
  fun i j => ⟨(Complex.abs_re_le_norm _).trans (h i j), (Complex.abs_im_le_norm _).trans (h i j)⟩

variable {ι ο κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]

def gapResidual (T : KrausChannel ι ο κ) (s : ℕ) (A : Matrix ι ι ℂ) (B : Matrix ο ο ℂ) : ℝ :=
  Complex.normSq ((A * Aᴴ).trace - 1) +
    ∑ i, ∑ j, Complex.normSq (((B * Bᴴ)^s - T.map (A * Aᴴ)) i j)

def gapValue (s a b : ℕ) (B : Matrix ο ο ℂ) : ℝ :=
  (2 : ℝ)^b - (2 : ℝ)^a * ((B * Bᴴ)^(s+1)).trace.re ^ s

private theorem gapResidual_nonpos (T : KrausChannel ι ο κ) (s : ℕ)
    (A : Matrix ι ι ℂ) (B : Matrix ο ο ℂ) :
    gapResidual T s A B ≤ 0 ↔ (A * Aᴴ).trace = 1 ∧ (B * Bᴴ)^s = T.map (A * Aᴴ) := by
  let M := (B * Bᴴ)^s - T.map (A * Aᴴ)
  have row (i : ο) : 0 ≤ ∑ j, Complex.normSq (M i j) :=
    sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hsum : 0 ≤ ∑ i, ∑ j, Complex.normSq (M i j) := sum_nonneg fun i _ => row i
  constructor
  · intro h
    change Complex.normSq ((A * Aᴴ).trace - 1) + (∑ i, ∑ j, Complex.normSq (M i j)) ≤ 0 at h
    have ht := Complex.normSq_nonneg ((A * Aᴴ).trace - 1)
    have hz := le_antisymm ((le_add_of_nonneg_left ht).trans h) hsum
    refine ⟨sub_eq_zero.mp (Complex.normSq_eq_zero.mp
      (le_antisymm ((le_add_of_nonneg_right hsum).trans h) ht)), ?_⟩
    apply sub_eq_zero.mp
    change M = 0
    ext i j : 1
    have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => row i)).mp hz i (mem_univ i)
    exact Complex.normSq_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (M i j))).mp hi j (mem_univ j))
  · rintro ⟨ht, he⟩
    simp [gapResidual, ht, he]

theorem strict_gap_iff (T : KrausChannel ι ο κ) {s : ℕ} (hs : 0 < s) (a b : ℕ) :
    (∀ ρ, (a : ℝ) - b < renyiBits (1 + (s : ℝ≥0)⁻¹) (T.output ρ)) ↔
    ∀ A B, BoxMatrix A → BoxMatrix B → 0 < max (gapResidual T s A B) (gapValue s a b B) := by
  constructor
  · intro h A B _ _
    apply lt_of_not_ge
    intro hn
    obtain ⟨hr, hv⟩ := max_le_iff.mp hn
    obtain ⟨ht, he⟩ := (gapResidual_nonpos T s A B).mp hr
    let ρ : DensityMatrix ι := ⟨A * Aᴴ, Matrix.posSemidef_self_mul_conjTranspose A, ht⟩
    exact (h ρ).not_ge ((renyi_le_iff_root_shift (T.output ρ) hs a b).mpr
      ⟨B * Bᴴ, Matrix.posSemidef_self_mul_conjTranspose B, he, sub_nonpos.mp hv⟩)
  · intro h
    apply (strict_output_iff T hs a b).mpr
    rintro ⟨A, B, ha, hb, ht, he, hw⟩
    exact (h A B (box_of_norm ha) (box_of_norm hb)).not_ge
      (max_le ((gapResidual_nonpos T s A B).mpr ⟨ht, he⟩) (sub_nonpos.mpr hw))

end Delayed.Proof

end
end

section

/- Delayed.Proof.GridInputs -/
/-!
# Addressing the variables in the two real polynomials

The first four coordinate tags distinguish the real and imaginary
parts of the two Gram factors. Unused variables may be set to zero.
-/

set_option autoImplicit false
open Nonadditivity.Channels
open scoped NNReal
namespace Delayed.Proof

noncomputable def gridMatrix (d k : ℕ) (x : ℕ → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j =>
    ⟨x (Nat.pair (2*k) (Nat.pair i j)), x (Nat.pair (2*k+1) (Nat.pair i j))⟩

variable {d e : ℕ}

private def boundedEntry (A : Matrix (Fin d) (Fin d) ℂ) (i j : ℕ) : ℂ :=
  if hi : i < d then if hj : j < d then A ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

private theorem boundedEntry_bounds (A : Matrix (Fin d) (Fin d) ℂ) (h : BoxMatrix A) (i j : ℕ) :
    |(boundedEntry A i j).re| ≤ 1 ∧ |(boundedEntry A i j).im| ≤ 1 := by
  unfold boundedEntry
  split
  · split
    · exact h _ _
    · simp
  · simp

theorem gridMatrix_surj (A : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin e) (Fin e) ℂ)
    (ha : BoxMatrix A) (hb : BoxMatrix B) :
    ∃ x, InCube x ∧ gridMatrix d 0 x = A ∧ gridMatrix e 1 x = B := by
  let f (k i j : ℕ) : ℝ :=
    if k = 0 then (boundedEntry A i j).re else if k = 1 then (boundedEntry A i j).im
    else if k = 2 then (boundedEntry B i j).re else (boundedEntry B i j).im
  let x (n : ℕ) := f n.unpair.1 n.unpair.2.unpair.1 n.unpair.2.unpair.2
  refine ⟨x, ?_, ?_, ?_⟩
  · intro n
    have h (k i j : ℕ) : |f k i j| ≤ 1 := by
      obtain ⟨ar,ai⟩ := boundedEntry_bounds A ha i j
      obtain ⟨br,bi⟩ := boundedEntry_bounds B hb i j
      unfold f
      split_ifs <;> assumption
    exact h _ _ _
  · ext i j : 1
    simp [gridMatrix, x, f, Nat.unpair_pair, boundedEntry]
  · ext i j : 1
    simp [gridMatrix, x, f, Nat.unpair_pair, boundedEntry]

theorem strict_cube_iff {κ : Type} [Fintype κ] (T : KrausChannel (Fin d) (Fin e) κ)
    {s : ℕ} (hs : 0 < s) (a b : ℕ) :
    (∀ ρ, (a : ℝ) - b < renyiBits (1 + (s : ℝ≥0)⁻¹) (T.output ρ)) ↔
    ∀ x, InCube x → 0 < max (gapResidual T s (gridMatrix d 0 x) (gridMatrix e 1 x))
      (gapValue s a b (gridMatrix e 1 x)) := by
  rw [strict_gap_iff T hs]
  constructor
  · exact fun h x hx => h _ _ (fun _ _ => ⟨hx _,hx _⟩) (fun _ _ => ⟨hx _,hx _⟩)
  · intro h A B ha hb
    obtain ⟨x,hx,rfl,rfl⟩ := gridMatrix_surj A B ha hb
    exact h x hx

end Delayed.Proof

end

section

/- Delayed.Proof.MainCode -/
/-!
# The computed channel has the required rate and entropy profile

Keep the numbering of the Q tensor block fixed when building the three
branches and when computing the Choi table of the square extension.
-/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel Nonadditivity.Entropy
open Nonadditivity.RegularizedHolevo
open scoped NNReal
namespace Delayed.Proof

theorem main_code {k o l u : ℕ} [NeZero k] [NeZero l] {κ η : Type} [Fintype κ] [Fintype η]
    (P : KrausChannel (Fin k) (Fin o) κ) (Q : KrausChannel (Fin l) (Fin u) η)
    (c c' : QTable) (hP : TableFor P c) (hQ : TableFor Q c')
    {N g L d t a b : ℕ} {β : ℝ≥0} (hN : 0 < N) (hg : 0 < g) (hβ : 1 ≤ β)
    (pass : PairTests P Q β N g L d t a b) :
    let z : PairCode := (((d,t),a,b),((k,o),c),((l,u),c'))
    let x := d+1
    let y := d+x
    ∃ (f : ℕ) (T : KrausChannel (Fin (2^(3*x+y))) (Fin (2^(3*x+y))) (Fin f)),
      TableFor T (mainCode L z) ∧ mixedUnitary T ∧
      (∀ ρ, T.output (T.output ρ) = maximallyMixed _) ∧
      (∀ j : ℕ, j+1 ≤ N →
        normalizedPowerHolevo T j = (x : ℝ) - t ∧
        ∀ α : ℝ≥0, α ≤ β → IsLeast (renyiBits α '' (positiveTensorPower T j).outputs)
          (((j+1 : ℕ) : ℝ) * (2 * (x : ℝ) + y + t))) ∧
      (∀ j : ℕ, L+1 ≤ j+1 →
        (x : ℝ) - t + g < normalizedPowerHolevo T j ∧
        ∀ α : ℝ≥0, α ≤ β → ∃ ρ, renyiBits α ((positiveTensorPower T j).output ρ) <
          ((j+1 : ℕ) : ℝ) * (2 * (x : ℝ) + y + t - g)) := by
  intro z x y
  obtain ⟨_,E,⟨I,hE⟩,branch⟩ := three_branches_table P (tensorChain (fun _ => Q) L)
    d t a b (chainNumber l L) (chainNumber u L) c (tablePower l u c' L) hP (hQ.power L)
    pass.reset (by simpa only [Fintype.card_fin] using! pass.left)
    (by simpa only [Fintype.card_fin] using! pass.right)
  obtain ⟨one,short,long⟩ := pair_sound E P Q hN pass branch
  have hi : 1+(k+l^L) ≤ 2^d := by simpa only [Fintype.card_fin] using! pass.input
  have hd : 2 * 2^d ≤ 2^x := (pow_succ' 2 d).symm.le
  have hf : (1+(k+l^L)) * 2^x ≤ 2^y :=
    (Nat.mul_le_mul_right _ hi).trans (pow_add 2 d x).symm.le
  exact endpoint_rates_table E x y I (Equiv.refl _) _ hd hf hE
    hN (Nat.succ_pos L) (Nat.cast_pos.mpr hg) hβ one short long

end Delayed.Proof

end

section

/- Delayed.Proof.PolyMatrix -/
/-!
# Square matrices of complex polynomial codes

All indices are natural numbers during compilation. The lookup returns
zero outside the table. At evaluation only the first n rows and columns
are used.
-/

namespace Delayed.Proof

def cpSum (n : ℕ) (f : ℕ → CPoly) : CPoly :=
  Nat.rec (motive := fun _ => CPoly) cpZero (fun i z => cpPlus z (f i)) n

theorem eval_cpSum (n : ℕ) (f : ℕ → CPoly) (x : ℕ → ℝ) :
    evalC (cpSum n f) x = ∑ i : Fin n, evalC (f i.val) x := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact eval_cpZero x
  | succ n ih =>
    rw [show cpSum (n+1) f = cpPlus (cpSum n f) (f n) from rfl,
      eval_cpPlus, ih, Fin.sum_univ_castSucc]
    rfl

abbrev PMat := List (List CPoly)

def pmGet (A : PMat) (i j : ℕ) : CPoly := (A.getD i []).getD j cpZero

def pmPack (n : ℕ) (f : ℕ → ℕ → CPoly) : PMat :=
  (List.range n).map fun i => (List.range n).map (f i)

noncomputable def evalM (n : ℕ) (A : PMat) (x : ℕ → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => evalC (pmGet A i.val j.val) x

private theorem get_range {β : Type} (n : ℕ) (f : ℕ → β) (d : β) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using! hi)]
  simp

theorem pmGet_pack (n : ℕ) (f : ℕ → ℕ → CPoly) {i j : ℕ} (hi : i < n) (hj : j < n) :
    pmGet (pmPack n f) i j = f i j := by
  rw [pmGet, pmPack, get_range _ _ _ hi, get_range _ _ _ hj]

theorem eval_pmPack (n : ℕ) (f : ℕ → ℕ → CPoly) (x : ℕ → ℝ) :
    evalM n (pmPack n f) x = Matrix.of (fun i j => evalC (f i.val j.val) x) := by
  ext i j : 1
  exact congrArg (fun z => evalC z x) (pmGet_pack n f i.isLt j.isLt)

section

open Primrec

variable {α : Type} [Primcodable α] {n : α → ℕ}

theorem cpSum_rec {f : α → ℕ → CPoly} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun a => cpSum (n a) (f a) :=
  nat_rec' (β := CPoly) (h := fun a p => cpPlus p.2 (f a p.1)) hn (const cpZero)
    (cpPlus_rec.comp (snd.comp snd) (hf.comp fst (fst.comp snd))).to₂

theorem pmGet_rec {A : α → PMat} {i j : α → ℕ}
    (hA : Primrec A) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun a => pmGet (A a) (i a) (j a) :=
  (list_getD cpZero).comp ((list_getD []).comp hA hi) hj

theorem pmPack_rec {f : α → ℕ → ℕ → CPoly} (hn : Primrec n)
    (hf : Primrec fun z : (α × ℕ) × ℕ => f z.1.1 z.1.2 z.2) :
    Primrec fun a => pmPack (n a) (f a) :=
  list_map (list_range.comp hn) (list_map (list_range.comp (hn.comp fst)) hf.to₂).to₂

end

end Delayed.Proof

end

section

/- Delayed.Proof.PolyApply -/
/-!
# Polynomial matrices from variables and Choi entries

The table acts on every matrix entry, with the two input indices
first. No choice of Kraus operators appears in the code.
-/

set_option autoImplicit false
open Noncomputability Nonadditivity.Channels
open scoped Matrix
namespace Delayed.Proof

def pmGrid (n k : ℕ) : PMat :=
  pmPack n fun i j =>
    (polyVar (Nat.pair (2*k) (Nat.pair i j)), polyVar (Nat.pair (2*k+1) (Nat.pair i j)))

def pmStar (n : ℕ) (A : PMat) : PMat :=
  pmPack n fun i j => cpStar (pmGet A j i)

def pmApply (d e : ℕ) (c : QTable) (A : PMat) : PMat :=
  pmPack e fun a b => cpSum d fun i => cpSum d fun j =>
    cpTimes (pmGet A i j) (cpConst (tableGet c i j a b))

theorem eval_pmGrid (n k : ℕ) (x : ℕ → ℝ) :
    evalM n (pmGrid n k) x = gridMatrix n k x := by
  rw [pmGrid, eval_pmPack]
  ext i j : 1
  simp only [gridMatrix, Matrix.of_apply, evalC, eval_polyVar]

theorem eval_pmStar (n : ℕ) (A : PMat) (x : ℕ → ℝ) :
    evalM n (pmStar n A) x = (evalM n A x)ᴴ := by
  rw [pmStar, eval_pmPack]
  ext i j : 1
  rw [Matrix.of_apply, eval_cpStar, Matrix.conjTranspose_apply]
  rfl

theorem eval_pmApply {d e : ℕ} {κ : Type} [Fintype κ] (T : KrausChannel (Fin d) (Fin e) κ)
    (c : QTable) (h : TableFor T c) (A : PMat) (x : ℕ → ℝ) :
    evalM e (pmApply d e c A) x = T.map (evalM d A x) := by
  rw [pmApply, eval_pmPack]
  ext a b : 1
  rw [Matrix.of_apply, table_map T c h]
  simp only [eval_cpSum, eval_cpTimes, eval_cpConst]
  rfl

open Primrec
variable {α : Type} [Primcodable α]

theorem pmGrid_rec : Primrec₂ pmGrid := by
  unfold Primrec₂
  change Primrec fun a : ℕ × ℕ => pmGrid a.1 a.2
  unfold pmGrid
  refine pmPack_rec fst ?_
  let Z := ((ℕ × ℕ) × ℕ) × ℕ
  have tag : Primrec (fun z : Z => 2*z.1.1.2) :=
    nat_mul.comp (const 2) (snd.comp (fst.comp fst))
  have ij : Primrec (fun z : Z => Nat.pair z.1.2 z.2) :=
    Primrec₂.natPair.comp (snd.comp fst) snd
  exact (polyVar_rec.comp (Primrec₂.natPair.comp tag ij)).pair
    (polyVar_rec.comp (Primrec₂.natPair.comp (succ.comp tag) ij))

theorem pmStar_rec {n : α → ℕ} {A : α → PMat} (hn : Primrec n) (hA : Primrec A) :
    Primrec fun a => pmStar (n a) (A a) :=
  pmPack_rec hn (cpStar_rec.comp (pmGet_rec (hA.comp (fst.comp fst)) snd (snd.comp fst)))

theorem pmApply_rec {d e : α → ℕ} {c : α → QTable} {A : α → PMat}
    (hd : Primrec d) (he : Primrec e) (hc : Primrec c) (hA : Primrec A) :
    Primrec fun a => pmApply (d a) (e a) (c a) (A a) := by
  unfold pmApply
  refine pmPack_rec he ?_
  refine cpSum_rec (hd.comp (fst.comp fst)) (Primrec₂.mk ?_)
  refine cpSum_rec (hd.comp (fst.comp (fst.comp fst))) (Primrec₂.mk ?_)
  let Z := (((α × ℕ) × ℕ) × ℕ) × ℕ
  have src : Primrec (fun z : Z => z.1.1.1.1) := fst.comp (fst.comp (fst.comp fst))
  exact cpTimes_rec.comp (pmGet_rec (hA.comp src) (snd.comp fst) snd)
    (cpConst_rec.comp (tableGet_rec (hc.comp src) (snd.comp fst) snd
      (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst))))

end Delayed.Proof

end

section

/- Delayed.Proof.PolyPowers -/
/-!
# Powers and traces of coded polynomial matrices

Multiplication takes the usual finite sum over the common index.
Starting the recursion from the identity also covers exponent zero.
-/

namespace Delayed.Proof

def pmMul (n : ℕ) (A B : PMat) : PMat :=
  pmPack n fun i j => cpSum n fun k => cpTimes (pmGet A i k) (pmGet B k j)

def pmOne (n : ℕ) : PMat :=
  pmPack n fun i j => if i = j then cpOne else cpZero

def pmPow (n : ℕ) (A : PMat) (s : ℕ) : PMat :=
  Nat.rec (motive := fun _ => PMat) (pmOne n) (fun _ B => pmMul n B A) s

def pmTrace (n : ℕ) (A : PMat) : CPoly :=
  cpSum n fun i => pmGet A i i

theorem eval_pmMul (n : ℕ) (A B : PMat) (x : ℕ → ℝ) :
    evalM n (pmMul n A B) x = evalM n A x * evalM n B x := by
  rw [pmMul, eval_pmPack]
  ext i j : 1
  rw [Matrix.of_apply, eval_cpSum, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact eval_cpTimes _ _ x

theorem eval_pmOne (n : ℕ) (x : ℕ → ℝ) : evalM n (pmOne n) x = 1 := by
  rw [pmOne, eval_pmPack]
  ext i j : 1
  rw [Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    simp [eval_cpOne]
  · have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
    rw [if_neg hv, if_neg h, eval_cpZero]

theorem eval_pmPow (n : ℕ) (A : PMat) (s : ℕ) (x : ℕ → ℝ) :
    evalM n (pmPow n A s) x = evalM n A x ^ s := by
  induction s with
  | zero => exact (eval_pmOne n x).trans (pow_zero _).symm
  | succ s ih =>
    rw [show pmPow n A (s+1) = pmMul n (pmPow n A s) A from rfl, eval_pmMul, ih, pow_succ]

theorem eval_pmTrace (n : ℕ) (A : PMat) (x : ℕ → ℝ) :
    evalC (pmTrace n A) x = (evalM n A x).trace := by
  rw [pmTrace, eval_cpSum]
  rfl

section

open Primrec
variable {α : Type} [Primcodable α] {n s : α → ℕ} {A B : α → PMat}

theorem pmMul_rec (hn : Primrec n) (hA : Primrec A) (hB : Primrec B) :
    Primrec fun a => pmMul (n a) (A a) (B a) := by
  unfold pmMul
  refine pmPack_rec hn ?_
  refine cpSum_rec (hn.comp (fst.comp fst)) (Primrec₂.mk ?_)
  have src : Primrec (fun z : ((α × ℕ) × ℕ) × ℕ => z.1.1.1) := fst.comp (fst.comp fst)
  exact cpTimes_rec.comp (pmGet_rec (hA.comp src) (snd.comp (fst.comp fst)) snd)
    (pmGet_rec (hB.comp src) snd (snd.comp fst))

theorem pmOne_rec : Primrec pmOne :=
  pmPack_rec (n := fun a => a) (f := fun _ i j => if i = j then cpOne else cpZero)
    .id (Primrec.ite (Primrec.eq.comp (snd.comp fst) snd) (const cpOne) (const cpZero))

theorem pmPow_rec (hn : Primrec n) (hA : Primrec A) (hs : Primrec s) :
    Primrec fun a => pmPow (n a) (A a) (s a) :=
  nat_rec' (β := PMat) (h := fun a p => pmMul (n a) p.2 (A a)) hs (pmOne_rec.comp hn)
    (pmMul_rec (hn.comp fst) (snd.comp snd) (hA.comp fst)).to₂

theorem pmTrace_rec (hn : Primrec n) (hA : Primrec A) :
    Primrec fun a => pmTrace (n a) (A a) :=
  cpSum_rec hn (pmGet_rec (hA.comp fst) snd snd).to₂

end

end Delayed.Proof

end

section

/- Delayed.Proof.PolyResidual -/
/-!
# The two polynomials of the strict entropy test

The first polynomial vanishes precisely on the normalization and root
equations. The second compares trace powers after clearing denominators.
Both codes are assembled from the rectangular channel table.
-/

set_option autoImplicit false
open Noncomputability Nonadditivity.Channels
open scoped Matrix
namespace Delayed.Proof

def polySum (n : ℕ) (f : ℕ → PolyCode) : PolyCode :=
  (cpSum n fun i => (f i, [])).1

def pmGram (n k : ℕ) : PMat :=
  pmMul n (pmGrid n k) (pmStar n (pmGrid n k))

def pmDistance (n : ℕ) (A B : PMat) : PolyCode :=
  polySum n fun i => polySum n fun j => cpNormSq (cpSub (pmGet A i j) (pmGet B i j))

def polyResidual (d e s : ℕ) (c : QTable) : PolyCode :=
  let A := pmGram d 0
  let B := pmGram e 1
  polyPlus (cpNormSq (cpSub (pmTrace d A) (cpConst ((1,0,0),(0,0,0)))))
    (pmDistance e (pmPow e B s) (pmApply d e c A))

def polyValue (e s a b : ℕ) : PolyCode :=
  let two := polyConst (2,0,0)
  let z := pmTrace e (pmPow e (pmGram e 1) (s+1))
  polyPlus (polyPow two b) (polyNeg (polyTimes (polyPow two a) (polyPow z.1 s)))

theorem eval_polySum (n : ℕ) (f : ℕ → PolyCode) (x : ℕ → ℝ) :
    evalTerms Fraction.val (polySum n f) x =
      ∑ i : Fin n, evalTerms Fraction.val (f i) x := by
  have h := congrArg Complex.re (eval_cpSum n (fun i => (f i, [])) x)
  rw [Complex.re_sum] at h
  exact h

theorem eval_pmGram (n k : ℕ) (x : ℕ → ℝ) :
    evalM n (pmGram n k) x = gridMatrix n k x * (gridMatrix n k x)ᴴ := by
  rw [pmGram, eval_pmMul, eval_pmStar, eval_pmGrid]

theorem eval_pmDistance (n : ℕ) (A B : PMat) (x : ℕ → ℝ) :
    evalTerms Fraction.val (pmDistance n A B) x =
      ∑ i, ∑ j, Complex.normSq ((evalM n A x - evalM n B x) i j) := by
  simp only [pmDistance, eval_polySum, eval_cpNormSq, eval_cpSub, Matrix.sub_apply]
  rfl

theorem eval_polyResidual {d e : ℕ} {κ : Type} [Fintype κ]
    (T : KrausChannel (Fin d) (Fin e) κ) (c : QTable) (h : TableFor T c) (s : ℕ) (x : ℕ → ℝ) :
    evalTerms Fraction.val (polyResidual d e s c) x =
      gapResidual T s (gridMatrix d 0 x) (gridMatrix e 1 x) := by
  have one : evalC (cpConst ((1,0,0),(0,0,0))) x = 1 := by
    rw [eval_cpConst]
    apply Complex.ext <;> simp [Fraction.val_eq]
  simp only [polyResidual, eval_polyPlus, eval_cpNormSq, eval_cpSub, eval_pmTrace,
    one, eval_pmDistance, eval_pmPow, eval_pmApply T c h, eval_pmGram, gapResidual]

theorem eval_polyValue (e s a b : ℕ) (x : ℕ → ℝ) :
    evalTerms Fraction.val (polyValue e s a b) x = gapValue s a b (gridMatrix e 1 x) := by
  have two : evalTerms Fraction.val (polyConst (2,0,0)) x = 2 := by
    simp [eval_polyConst, Fraction.val_eq]
  have re (z : CPoly) : evalTerms Fraction.val z.1 x = (evalC z x).re := rfl
  simp only [polyValue, eval_polyPlus, eval_polyNeg, eval_polyTimes, eval_polyPow,
    two, re, eval_pmTrace, eval_pmPow, eval_pmGram, gapValue, sub_eq_add_neg]

end Delayed.Proof

end

section

/- Delayed.Proof.PolySearch -/
/-!
# Semideciding a strict entropy bound from a rational Choi table

A mesh is checked by a primitive recursive predicate. For valid channel
tables, existence of a passing mesh is equivalent to a strict lower
bound on every output. The input may be mixed.
-/

set_option autoImplicit false
open Primrec Noncomputability Nonadditivity.Channels
open scoped NNReal
namespace Delayed.Proof

variable {α : Type} [Primcodable α]

theorem polySum_rec {n : α → ℕ} {f : α → ℕ → PolyCode} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun a => polySum (n a) (f a) :=
  fst.comp (cpSum_rec (f := fun a i => (f a i, [])) hn
    (Primrec₂.mk ((hf.comp fst snd).pair (const []))))

theorem pmGram_rec {n k : α → ℕ} (hn : Primrec n) (hk : Primrec k) :
    Primrec fun a => pmGram (n a) (k a) :=
  pmMul_rec hn (pmGrid_rec.comp hn hk) (pmStar_rec hn (pmGrid_rec.comp hn hk))

theorem pmDistance_rec {n : α → ℕ} {A B : α → PMat} (hn : Primrec n)
    (hA : Primrec A) (hB : Primrec B) :
    Primrec fun a => pmDistance (n a) (A a) (B a) := by
  unfold pmDistance
  refine polySum_rec hn (Primrec₂.mk ?_)
  refine polySum_rec (hn.comp fst) (Primrec₂.mk ?_)
  exact cpNormSq_rec.comp (cpSub_rec.comp
    (pmGet_rec (hA.comp (fst.comp fst)) (snd.comp fst) snd)
    (pmGet_rec (hB.comp (fst.comp fst)) (snd.comp fst) snd))

theorem polyResidual_rec {d e s : α → ℕ} {c : α → QTable}
    (hd : Primrec d) (he : Primrec e) (hs : Primrec s) (hc : Primrec c) :
    Primrec fun z => polyResidual (d z) (e z) (s z) (c z) := by
  have A := pmGram_rec hd (const 0)
  have B := pmGram_rec he (const 1)
  exact polyPlus_rec.comp (cpNormSq_rec.comp
    (cpSub_rec.comp (pmTrace_rec hd A) (const (cpConst ((1,0,0),(0,0,0))))))
    (pmDistance_rec he (pmPow_rec he B hs) (pmApply_rec hd he hc A))

theorem polyValue_rec {e s a b : α → ℕ}
    (he : Primrec e) (hs : Primrec s) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun z => polyValue (e z) (s z) (a z) (b z) := by
  have t := pmTrace_rec he (pmPow_rec he (pmGram_rec he (const 1)) (succ.comp hs))
  exact polyPlus_rec.comp (polyPow_rec.comp (const (polyConst (2,0,0))) hb)
    (polyNeg_rec.comp (polyTimes_rec.comp (polyPow_rec.comp (const (polyConst (2,0,0))) ha)
      (polyPow_rec.comp (fst.comp t) hs)))

def EntropyMesh (d e s a b : ℕ) (c : QTable) (n : ℕ) : Prop :=
  MeshPass (polyResidual d e s c) (polyValue e s a b) n

theorem entropyMesh_rec {d e s a b n : α → ℕ} {c : α → QTable}
    (hd : Primrec d) (he : Primrec e) (hs : Primrec s) (ha : Primrec a) (hb : Primrec b)
    (hc : Primrec c) (hn : Primrec n) :
    PrimrecPred fun z => EntropyMesh (d z) (e z) (s z) (a z) (b z) (c z) (n z) :=
  meshPass_rec (polyResidual_rec hd he hs hc) (polyValue_rec he hs ha hb) hn

theorem entropy_mesh_iff {d e s : ℕ} {κ : Type} [Fintype κ]
    (T : KrausChannel (Fin d) (Fin e) κ) (c : QTable) (h : TableFor T c)
    (hs : 0 < s) (a b : ℕ) :
    (∀ ρ, (a : ℝ) - b < renyiBits (1 + (s:ℝ≥0)⁻¹) (T.output ρ)) ↔
      ∃ n, EntropyMesh d e s a b c n := by
  unfold EntropyMesh
  rw [← mesh_iff, strict_cube_iff T hs]
  simp only [eval_polyResidual T c h, eval_polyValue]

end Delayed.Proof

end

section

/- Delayed.Proof.ShortTable -/
/-!
# Mesh certificates for short branch strings

The test uses one table for the entire string. Relabeling the full input
and output spaces preserves the entropy bound for arbitrary joint states.
-/

open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel Nonadditivity.Entropy
open scoped NNReal

namespace Delayed.Proof

def ShortMesh (d e d' e' s i j L t a b : ℕ) (c c' : QTable) (n : ℕ) : Prop :=
  EntropyMesh (d^i * d'^(j*L)) (e^i * e'^(j*L)) s ((i+j)*t) (i*a+j*b)
    (tensorTable (d^i) (e^i) (d'^(j*L)) (e'^(j*L))
      (tablePower d e c i) (tablePower d' e' c' (j*L))) n

open Primrec in
theorem shortMesh_rec {α : Type} [Primcodable α]
    {d e d' e' s i j L t a b n : α → ℕ} {c c' : α → QTable}
    (hd : Primrec d) (he : Primrec e) (hd' : Primrec d') (he' : Primrec e')
    (hs : Primrec s) (hi : Primrec i) (hj : Primrec j) (hL : Primrec L)
    (ht : Primrec t) (ha : Primrec a) (hb : Primrec b)
    (hc : Primrec c) (hc' : Primrec c') (hn : Primrec n) :
    PrimrecPred fun z => ShortMesh (d z) (e z) (d' z) (e' z) (s z) (i z) (j z)
      (L z) (t z) (a z) (b z) (c z) (c' z) (n z) := by
  have hjL := nat_mul.comp hj hL
  have hdi := tableDimPow_rec.comp hd hi
  have hei := tableDimPow_rec.comp he hi
  have hdj := tableDimPow_rec.comp hd' hjL
  have hej := tableDimPow_rec.comp he' hjL
  exact entropyMesh_rec (nat_mul.comp hdi hdj) (nat_mul.comp hei hej) hs
    (nat_mul.comp (nat_add.comp hi hj) ht)
    (nat_add.comp (nat_mul.comp hi ha) (nat_mul.comp hj hb))
    (tensorTable_rec hdi hei hdj hej (tablePower_rec hd he hc hi)
      (tablePower_rec hd' he' hc' hjL)) hn

theorem BasisTable.entropy_mesh_iff {ι ο κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ο] [DecidableEq ο] [Fintype κ] {d e s : ℕ}
    {T : KrausChannel ι ο κ} {I : ι ≃ Fin d} {O : ο ≃ Fin e} {c : QTable}
    (h : BasisTable T I O c) (hs : 0 < s) (a b : ℕ) :
    (∀ ρ, (a : ℝ) - b < renyiBits (1 + (s:ℝ≥0)⁻¹) (T.output ρ)) ↔
      ∃ n, EntropyMesh d e s a b c n := by
  rw [← Delayed.Proof.entropy_mesh_iff _ c h.reindex hs]
  have out (ρ : DensityMatrix ι) :
      (T.reindex I O).output (ρ.reindex I) = (T.output ρ).reindex O :=
    DensityMatrix.ext (T.reindex_map I O ρ.matrix)
  constructor
  · intro hT σ
    have back : (σ.reindex I.symm).reindex I = σ :=
      DensityMatrix.ext ((Matrix.reindex I I).apply_symm_apply σ.matrix)
    rw [← back, out, renyiBits_reindex]
    exact hT _
  · intro hT ρ
    specialize hT (ρ.reindex I)
    rw [out, renyiBits_reindex] at hT
    exact hT

theorem short_test_iff {d e d' e' s : ℕ} {κ η : Type} [Fintype κ] [Fintype η]
    (P : KrausChannel (Fin d) (Fin e) κ) (Q : KrausChannel (Fin d') (Fin e') η)
    (c c' : QTable) (hP : TableFor P c) (hQ : TableFor Q c') (hs : 0 < s)
    (i j L t a b : ℕ) :
    (∀ ρ, i*((t:ℝ)-a) + j*((t:ℝ)-b) < renyiBits (1 + (s:ℝ≥0)⁻¹)
      (((tensorChain (fun _ => P) i).tensor (tensorChain (fun _ => Q) (j*L))).output ρ)) ↔
      ∃ n, ShortMesh d e d' e' s i j L t a b c c' n := by
  have ht : i*((t:ℝ)-a) + j*((t:ℝ)-b) = (((i+j)*t : ℕ) : ℝ) - (i*a+j*b : ℕ) := by
    push_cast
    ring
  rw [ht]
  exact ((hP.power i).tensor (hQ.power (j*L))).entropy_mesh_iff hs ((i+j)*t) (i*a+j*b)

end Delayed.Proof

end

section

/- Delayed.Proof.ShortCheck -/
/-!
# One finite certificate for all short strings

Each valid pair of multiplicities has its own mesh size. Only the square
of indices from zero through N is read. The empty string and pairs above
the cutoff impose no condition.
-/

open Noncomputability Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open Nonadditivity.Entropy
open scoped NNReal

namespace Delayed.Proof

abbrev ShortWitness := List (List ℕ)

def ShortCheck (d e k l s N L t a b : ℕ) (c c' : QTable) (w : ShortWitness) : Prop :=
  ∀ i < N+1, ∀ j < N+1, ¬(i+j ≤ N ∧ 0 < i+j) ∨
    ShortMesh d e k l s i j L t a b c c' ((w.getD i []).getD j 0)

open Primrec in
theorem shortCheck_rec {α : Type} [Primcodable α] {d e k l s N L t a b : α → ℕ}
    {c c' : α → QTable} {w : α → ShortWitness}
    (hd : Primrec d) (he : Primrec e) (hk : Primrec k) (hl : Primrec l)
    (hs : Primrec s) (hN : Primrec N) (hL : Primrec L) (ht : Primrec t)
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (hc' : Primrec c') (hw : Primrec w) :
    PrimrecPred fun z => ShortCheck (d z) (e z) (k z) (l z) (s z) (N z) (L z)
      (t z) (a z) (b z) (c z) (c' z) (w z) := by
  unfold ShortCheck
  refine GramCode.bounded (succ.comp hN) ?_
  refine GramCode.bounded (succ.comp (hN.comp fst)) ?_
  have hz : Primrec (fun x : (α × ℕ) × ℕ => x.1.1) := fst.comp fst
  have hi : Primrec (fun x : (α × ℕ) × ℕ => x.1.2) := snd.comp fst
  have hij := nat_add.comp hi snd
  have hn := (list_getD 0).comp ((list_getD []).comp (hw.comp hz) hi) snd
  exact ((nat_le.comp hij (hN.comp hz)).and (nat_lt.comp (const 0) hij)).not.or
    (shortMesh_rec (hd.comp hz) (he.comp hz) (hk.comp hz) (hl.comp hz)
      (hs.comp hz) hi snd (hL.comp hz) (ht.comp hz) (ha.comp hz) (hb.comp hz)
      (hc.comp hz) (hc'.comp hz) hn)

theorem shortCheck_iff {d e k l s : ℕ} {κ η : Type} [Fintype κ] [Fintype η]
    (P : KrausChannel (Fin d) (Fin e) κ) (Q : KrausChannel (Fin k) (Fin l) η)
    (c c' : QTable) (hP : TableFor P c) (hQ : TableFor Q c') (hs : 0 < s)
    (N L t a b : ℕ) :
    (∃ w, ShortCheck d e k l s N L t a b c c' w) ↔
    (∀ i j : ℕ, i+j ≤ N → 0 < i+j → ∀ ρ,
      i*((t:ℝ)-a) + j*((t:ℝ)-b) < renyiBits (1 + (s:ℝ≥0)⁻¹)
        (((tensorChain (fun _ => P) i).tensor (tensorChain (fun _ => Q) (j*L))).output ρ)) := by
  constructor
  · rintro ⟨w, hw⟩ i j hN hpos
    apply (short_test_iff P Q c c' hP hQ hs i j L t a b).mpr
    exact ⟨_, (hw i (by omega) j (by omega)).resolve_left (fun h => h ⟨hN, hpos⟩)⟩
  · intro h
    have witnesses (i j : ℕ) : ∃ n, ¬(i+j ≤ N ∧ 0 < i+j) ∨
        ShortMesh d e k l s i j L t a b c c' n := by
      by_cases hvalid : i+j ≤ N ∧ 0 < i+j
      · obtain ⟨n, hn⟩ := (short_test_iff P Q c c' hP hQ hs i j L t a b).mp
          (h i j hvalid.1 hvalid.2)
        exact ⟨n, Or.inr hn⟩
      · exact ⟨0, Or.inl hvalid⟩
    choose f hf using witnesses
    refine ⟨(List.range (N+1)).map fun i => (List.range (N+1)).map (f i), ?_⟩
    intro i hi j hj
    simpa [List.getD_eq_getElem?_getD, hi, hj] using! hf i j

end Delayed.Proof

end

section

/- Delayed.Proof.PairCheck -/
/-!
# Testing a proposed pair and its finite certificates

The result code records only the dimensions, padding and the two Choi
tables. The Gram factors, mesh sizes and rank witnesses can be discarded
after the search.
-/

set_option autoImplicit false
open Nonadditivity.Channels
open scoped NNReal
namespace Delayed.Proof

abbrev PairWitness := (GramWitness × GramWitness) × ShortWitness × LongWitness

def PairCheck (s K N g Δ : ℕ) (z : PairCode) (w : PairWitness) : Prop :=
  let ((d,t),a,b) := z.1
  let ((k,o),c) := z.2.1
  let ((l,u),c') := z.2.2
  let L := N+Δ-1
  PairBudget K N g Δ d t a b k o l u ∧
    ChannelCheck k o c w.1.1 ∧ ChannelCheck l u c' w.1.2 ∧
    ShortCheck k o l u s N L t a b c c' w.2.1 ∧
    LongCheck k o l u c c' L g t a b w.2.2

def RealizesPair (s K N g Δ : ℕ) (z : PairCode) : Prop :=
  let ((d,t),a,b) := z.1
  let ((k,o),c) := z.2.1
  let ((l,u),c') := z.2.2
  (5*d+4)*Δ ≤ K*g*(N+Δ)^2 ∧ 0 < k ∧ 0 < l ∧
    ∃ (v w : ℕ) (P : KrausChannel (Fin k) (Fin o) (Fin v))
      (Q : KrausChannel (Fin l) (Fin u) (Fin w)),
      TableFor P c ∧ TableFor Q c' ∧ PairTests P Q (1+(s:ℝ≥0)⁻¹) N g (N+Δ-1) d t a b

theorem pairCheck_iff {s : ℕ} (hs : 0 < s) (K N g Δ : ℕ) (z : PairCode) :
    (∃ w, PairCheck s K N g Δ z w) ↔ RealizesPair s K N g Δ z := by
  rcases z with ⟨⟨⟨d,t⟩,a,b⟩,⟨⟨k,o⟩,c⟩,⟨l,u⟩,c'⟩
  let L := N+Δ-1
  constructor
  · rintro ⟨w, ⟨size,hk,hl,hi,hr,ha,hb⟩, hv, hw, hshort, hlong⟩
    obtain ⟨v,P,hP⟩ := (channelCheck_iff k o c).mp ⟨w.1.1, hv⟩
    obtain ⟨r,Q,hQ⟩ := (channelCheck_iff l u c').mp ⟨w.1.2, hw⟩
    refine ⟨size,hk,hl,v,r,P,Q,hP,hQ, ?_, hr, ?_, ?_, (exists_table_iff P).mp ⟨c,hP⟩,
      (exists_table_iff Q).mp ⟨c',hQ⟩,
      (shortCheck_iff P Q c c' hP hQ hs N L t a b).mp ⟨w.2.1,hshort⟩,
      (long_table_iff P Q c c' hP hQ L g t a b).mpr
        ((longCheck_iff k o l u c c' L g t a b).mp ⟨w.2.2,hlong⟩)⟩
    · simpa only [Fintype.card_fin] using! hi
    · simpa only [Fintype.card_fin] using! ha
    · simpa only [Fintype.card_fin] using! hb
  · rintro ⟨size,hk,hl,v,r,P,Q,hP,hQ,H⟩
    obtain ⟨A,hA⟩ := (channelCheck_iff k o c).mpr ⟨v,P,hP⟩
    obtain ⟨B,hB⟩ := (channelCheck_iff l u c').mpr ⟨r,Q,hQ⟩
    obtain ⟨S,hS⟩ := (shortCheck_iff P Q c c' hP hQ hs N L t a b).mpr H.short
    obtain ⟨R,hR⟩ := (longCheck_iff k o l u c c' L g t a b).mpr
      ((long_table_iff P Q c c' hP hQ L g t a b).mp H.long)
    refine ⟨((A,B),S,R), ⟨size,hk,hl,?_,H.reset,?_,?_⟩,hA,hB,hS,hR⟩
    · simpa only [Fintype.card_fin] using! H.input
    · simpa only [Fintype.card_fin] using! H.left
    · simpa only [Fintype.card_fin] using! H.right

open Primrec in
theorem pairCheck_rec {α : Type} [Primcodable α] {s K N g Δ : α → ℕ}
    {z : α → PairCode} {w : α → PairWitness}
    (hs : Primrec s) (hK : Primrec K) (hN : Primrec N) (hg : Primrec g)
    (hΔ : Primrec Δ) (hz : Primrec z) (hw : Primrec w) :
    PrimrecPred fun x => PairCheck (s x) (K x) (N x) (g x) (Δ x) (z x) (w x) := by
  have d := fst.comp (fst.comp (fst.comp hz))
  have t := snd.comp (fst.comp (fst.comp hz))
  have a := fst.comp (snd.comp (fst.comp hz))
  have b := snd.comp (snd.comp (fst.comp hz))
  have P := fst.comp (snd.comp hz)
  have Q := snd.comp (snd.comp hz)
  have k := fst.comp (fst.comp P)
  have o := snd.comp (fst.comp P)
  have l := fst.comp (fst.comp Q)
  have u := snd.comp (fst.comp Q)
  have L := nat_sub.comp (nat_add.comp hN hΔ) (const 1)
  exact (pairBudget_rec hK hN hg hΔ d t a b k o l u).and
    ((channelCheck_rec k o (snd.comp P) (fst.comp (fst.comp hw))).and
      ((channelCheck_rec l u (snd.comp Q) (snd.comp (fst.comp hw))).and
        ((shortCheck_rec k o l u hs hN L t a b (snd.comp P) (snd.comp Q)
          (fst.comp (snd.comp hw))).and
        (longCheck_rec k o l u (snd.comp P) (snd.comp Q) L hg t a b
          (snd.comp (snd.comp hw))))))

end Delayed.Proof

end

section

/- Delayed.Proof.ReferenceCode -/
/-! # A computed comparison channel with rate independent of block length -/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Entropy Nonadditivity.RegularizedHolevo
namespace Delayed.Proof

theorem reference_code (d t : ℕ) (hr : 2^t ≤ 2^d) :
    let x := d+1
    let y := d+x
    ∃ (f : ℕ) (T : KrausChannel (Fin (2^(3*x+y))) (Fin (2^(3*x+y))) (Fin f)),
      TableFor T (referenceCode d t) ∧ mixedUnitary T ∧
      (∀ ρ, T.output (T.output ρ) = maximallyMixed _) ∧
      (∀ j, normalizedPowerHolevo T j = (x : ℝ) - t) := by
  intro x y
  obtain ⟨E,hE⟩ := exists_reset_channel Unit (maximallyMixed (Fin (2^t)))
  have hd : 2 * 2^t ≤ 2^x := (Nat.mul_le_mul_left 2 hr).trans (pow_succ' 2 d).symm.le
  have hpos : 1 ≤ 2^d := Nat.succ_le_of_lt (pow_pos (by decide) d)
  have hf : 1 * 2^x ≤ 2^y :=
    (Nat.mul_le_mul_right _ hpos).trans (pow_add 2 d x).symm.le
  obtain ⟨f,T,hc,hu,he,h⟩ := transfer_qubits_table E x y finOneEquiv.symm
    (Equiv.refl _) _ hd hf (reset_basis_table E hE)
  refine ⟨f,T,hc,hu,he,fun j => ?_⟩
  apply (h j (t : ℝ) 0).1
  simpa only [renyiBits_uniform_qubits] using!
    constant_power_least E (maximallyMixed (Fin (2^t))) hE j 1

end Delayed.Proof

end

section

/- Delayed.Proof.FinalRates -/
/-! # Interpreting both output tables and the signed fields of the header -/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Entropy Nonadditivity.RegularizedHolevo
open scoped NNReal
namespace Delayed.Proof

private theorem read_main {q f : ℕ} (T : KrausChannel (Fin q) (Fin q) (Fin f))
    (L : ℕ) (z : PairCode) (h : TableFor T (mainCode L z)) :
    encodesChoi T (fun i => compiledEntry ((L,z),false,i)) :=
  tableFor_choi T (mainCode L z) h

private theorem read_reference {q f : ℕ} (T : KrausChannel (Fin q) (Fin q) (Fin f))
    (L : ℕ) (z : PairCode) (h : TableFor T (referenceCode z.1.1.1 z.1.1.2)) :
    encodesChoi T (fun i => compiledEntry ((L,z),true,i)) :=
  tableFor_choi T (referenceCode z.1.1.1 z.1.1.2) h

theorem final_rates {s K N g Δ : ℕ} {z : PairCode}
    (hN : 0 < N) (hg : 0 < g) (hΔ : 0 < Δ) (pass : RealizesPair s K N g Δ z) :
    let h := pairHeader z
    let q := h.1
    let R : ℤ := (h.2.1.1 : ℤ) - h.2.1.2
    let t : ℤ := (h.2.2.1 : ℤ) - h.2.2.2
    q * Δ ≤ K * g * (N + Δ) ^ 2 ∧
    ∃ (f f₀ : ℕ) (T : KrausChannel (Fin (2 ^ q)) (Fin (2 ^ q)) (Fin f))
      (T₀ : KrausChannel (Fin (2 ^ q)) (Fin (2 ^ q)) (Fin f₀)),
      encodesChoi T (fun ijab => compiledEntry ((N+Δ-1,z), false, ijab)) ∧
      encodesChoi T₀ (fun ijab => compiledEntry ((N+Δ-1,z), true, ijab)) ∧
      mixedUnitary T ∧ mixedUnitary T₀ ∧
      (∀ ρ, T.output (T.output ρ) = maximallyMixed _) ∧
      (∀ ρ, T₀.output (T₀.output ρ) = maximallyMixed _) ∧
      (∀ j : ℕ, normalizedPowerHolevo T₀ j = (R : ℝ)) ∧
      (∀ j : ℕ, j + 1 ≤ N →
        normalizedPowerHolevo T j = (R : ℝ) ∧
        ∀ α : ℝ≥0, (α : ℝ) ≤ 1 + (s:ℝ)⁻¹ →
          IsLeast (renyiBits α '' (positiveTensorPower T j).outputs)
            (((j + 1 : ℕ) : ℝ) * (t : ℝ))) ∧
      (∀ j : ℕ, N + Δ ≤ j + 1 →
        (R : ℝ) + g < normalizedPowerHolevo T j ∧
        ∀ α : ℝ≥0, (α : ℝ) ≤ 1 + (s:ℝ)⁻¹ →
          ∃ ρ, renyiBits α ((positiveTensorPower T j).output ρ) <
            ((j + 1 : ℕ) : ℝ) * ((t : ℝ) - g)) := by
  let d := z.1.1.1
  let t := z.1.1.2
  let k := z.2.1.1.1
  let l := z.2.2.1.1
  obtain ⟨size,hk,hl,v,w,P,Q,hP,hQ,H⟩ := pass
  letI : NeZero k := ⟨hk.ne'⟩
  letI : NeZero l := ⟨hl.ne'⟩
  let x := d+1
  let y := d+x
  let L := N+Δ-1
  have hβ : (1:ℝ≥0) ≤ 1 + (s:ℝ≥0)⁻¹ := le_add_of_nonneg_right (by positivity)
  obtain ⟨f,T,ht,hu,he,hshort,hlong⟩ := main_code P Q z.2.1.2 z.2.2.2 hP hQ hN hg hβ H
  obtain ⟨f₀,T₀,ht₀,hu₀,he₀,h₀⟩ := reference_code d t H.reset
  have hsize : (3*x+y)*Δ ≤ K*g*(N+Δ)^2 := by
    rw [show 3*x+y = 5*d+4 by unfold y x; omega]
    exact size
  have hR : (((x:ℤ) - t : ℤ) : ℝ) = (x:ℝ) - t := by simp
  have ht' : ((((2*x+y+t : ℕ) : ℤ) - (0:ℕ) : ℤ) : ℝ) =
      2 * (x:ℝ) + y + t := by simp
  dsimp only [pairHeader]
  rw [hR, ht']
  refine ⟨hsize,f,f₀,T,T₀,read_main T L z ht,read_reference T₀ L z ht₀,
    hu,hu₀,he,he₀,?_,?_,?_⟩
  · exact h₀
  · intro j hj
    refine ⟨(hshort j hj).1,fun α hα => (hshort j hj).2 α ?_⟩
    exact_mod_cast hα
  · intro j hj
    have hj' : L+1 ≤ j+1 := by unfold L; omega
    refine ⟨(hlong j hj').1,fun α hα => (hlong j hj').2 α ?_⟩
    exact_mod_cast hα

end Delayed.Proof

end


