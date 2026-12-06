-- Prove2me | Definitions.hex_a0.hex_ca.Def_RNotes_PartII_Chapter01_Entry_1_4_6
-- name    : RNotes_PartII_Chapter01_Entry_1_4_6
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:31:52.26911+00:00
-- url     : https://prove2.me/theorems/a0ca650d-f2eb-5f18-82b3-1e15fe91b745
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_4_6
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_4_6` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 202 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_4_6 of the rnote repository at 163a232e.

import Definitions.hex_de.hex_2b.Def_RNotes_PartII_Chapter01_ParityHeine
import Definitions.hex_e1.hex_67.Def_RNotes_PartII_Chapter01_Entry_1_4_4
import Definitions.hex_da.hex_18.Def_RNotes_PartII_Chapter01_EntirePochSeries
import Mathlib.Analysis.Analytic.IsolatedZeros

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.6

The source first specializes Theorem 1.2.2 and takes a singular parameter
limit.  This splits the source series into even and odd auxiliary series.
It then applies the `h = 2` Heine transformation separately to those two
series.

There is an analytic point hidden by the printed proof: the intermediate
even and odd series converge only when `‖a*q‖ < 1`, whereas the final three
quadratically decaying series converge for every complex `a`.  The local
identity is therefore extended in the parameter `a` by the complex identity
theorem; no divergent intermediate series is assigned a value.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_6

open RNotes
open Filter
open scoped Topology

/-- The chapter-wide convention `‖q‖ < 1`. -/
def sourceDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The fourth power of a chapter parameter is still inside the unit disk. -/
theorem norm_q_four_lt_one (q : ℂ) (hq : sourceDomain q) :
    ‖q ^ 4‖ < 1 := by
  rw [show q ^ 4 = (q ^ 2) ^ 2 by ring]
  exact Heine.norm_sq_lt_one (q ^ 2) (Heine.norm_sq_lt_one q hq)

/-- The summand on the left side of Entry 1.4.6. -/
noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (a * q) q n * q ^ (n ^ 2) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The series on the left side of Entry 1.4.6. -/
noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

/-- The first summand on the right side of Entry 1.4.6. -/
noncomputable def firstRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n *
      RNotes.Upstream.finiteQPoch (a ^ 2 * q ^ 2) (q ^ 2) (2 * n) *
      q ^ (2 * n ^ 2) /
    RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n

/-- The first series on the right side. -/
noncomputable def firstRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, firstRightTerm a q n

/--
The second source sum, reindexed from `n ≥ 1` to `m ≥ 0`.  Its exponent is
`(m+1)(m+2)/2`.
-/
noncomputable def secondRightTerm (a q : ℂ) (m : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (a ^ 2 * q ^ 2) (q ^ 2) m *
      (-q) ^ RNotesQseries.triangular (m + 1) /
    RNotes.Upstream.finiteQPoch (-q) (-q) m

/-- The reindexed second series on the right side. -/
noncomputable def secondRightSeries (a q : ℂ) : ℂ :=
  ∑' m : ℕ, secondRightTerm a q m

/-- The quotient identity exactly as printed. -/
noncomputable def statement (a q : ℂ) : Prop :=
  qPochhammerInfinity (-a * q) q /
        qPochhammerInfinity (-q) q *
      leftSeries a q =
    firstRightSeries a q - a * secondRightSeries a q

/-! ## Automatic denominator admissibility -/

/--
A q-Pochhammer parameter strictly inside the unit disk has no zero finite
prefix when its base is also inside the unit disk.
-/
theorem denominatorAdmissible_of_norm_lt_one (c Q : ℂ)
    (hc : ‖c‖ < 1) (hQ : ‖Q‖ < 1) :
    ParityHeine.DenominatorAdmissible c Q := by
  intro n
  apply finiteQPoch_ne_zero_of_factors
  intro k
  rw [qPochhammerFactor]
  apply sub_ne_zero.mpr
  intro hfactor
  have hnorm : ‖c‖ * ‖Q‖ ^ k = 1 := by
    rw [← norm_pow, ← norm_mul, ← hfactor]
    simp
  have hpow : ‖Q‖ ^ k ≤ 1 :=
    pow_le_one₀ (norm_nonneg Q) hQ.le
  have hlt : ‖c‖ * ‖Q‖ ^ k < 1 := by
    calc
      _ ≤ ‖c‖ * 1 :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg c)
      _ = ‖c‖ := by ring
      _ < 1 := hc
  exact (ne_of_lt hlt) hnorm

/-- Every denominator occurring in the printed formula is nonzero. -/
theorem sourceDenominators (q : ℂ) (hq : sourceDomain q) :
    (∀ n : ℕ,
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n ≠ 0) ∧
    (∀ n : ℕ,
      RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n ≠ 0) ∧
    (∀ n : ℕ,
      RNotes.Upstream.finiteQPoch (-q) (-q) n ≠ 0) := by
  have hq2 := Heine.norm_sq_lt_one q hq
  have hq4 : ‖q ^ 4‖ < 1 := by
    simpa [show q ^ 4 = (q ^ 2) ^ 2 by ring] using
      Heine.norm_sq_lt_one (q ^ 2) hq2
  refine ⟨?_, ?_, ?_⟩
  · exact fun n => finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  · exact fun n => finiteEulerPochhammer_ne_zero (q ^ 4) hq4 n
  · exact denominatorAdmissible_of_norm_lt_one (-q) (-q)
      (by simpa [sourceDomain] using hq) (by first | exact hq | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [sourceDomain] using hq )

/-! ## The limiting parity transformation -/

/-- The series before its even/odd decomposition. -/
noncomputable def parityLeftTerm (b q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch b q n * q ^ (n ^ 2) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The series before its even/odd decomposition. -/
noncomputable def parityLeftSeries (b q : ℂ) : ℂ :=
  ∑' n : ℕ, parityLeftTerm b q n

/-- The even auxiliary summand in equation (1.4.2). -/
noncomputable def parityEvenTerm (b q : ℂ) (m : ℕ) : ℂ :=
  b ^ (2 * m) /
    (RNotes.Upstream.finiteQPoch q q (2 * m) *
      RNotes.Upstream.finiteQPoch (-q) (q ^ 2) m)

/-- The even auxiliary series in equation (1.4.2). -/
noncomputable def parityEvenSeries (b q : ℂ) : ℂ :=
  ∑' m : ℕ, parityEvenTerm b q m

/-- The odd auxiliary summand in equation (1.4.2). -/
noncomputable def parityOddTerm (b q : ℂ) (m : ℕ) : ℂ :=
  b ^ (2 * m + 1) /
    (RNotes.Upstream.finiteQPoch q q (2 * m + 1) *
      RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 2) m)

/-- The odd auxiliary series in equation (1.4.2). -/
noncomputable def parityOddSeries (b q : ℂ) : ℂ :=
  ∑' m : ℕ, parityOddTerm b q m

/-- Maximum of the two geometric ratios controlled by the deformation. -/
noncomputable def auxiliaryMaximum (b q : ℂ) : ℝ :=
  max ‖q‖ (‖b‖ ^ 2)

/-- A positive radius small enough for all three dominated-convergence bounds. -/
noncomputable def auxiliaryRadius (b q : ℂ) : ℝ :=
  (1 - auxiliaryMaximum b q) / 2

/-- The auxiliary radius regarded as a complex number. -/
noncomputable def auxiliaryScale (b q : ℂ) : ℂ :=
  (auxiliaryRadius b q : ℝ)

/-- A nonzero geometric sequence tending to zero. -/
noncomputable def auxiliaryParameter (b q : ℂ) (N : ℕ) : ℂ :=
  auxiliaryScale b q * (q ^ 2) ^ N

/-- The singular finite product in polynomial form. -/
noncomputable def scaledSquarePoch (q τ : ℂ) (n : ℕ) : ℂ :=
  Entry_1_3_2.scaledFinitePoch τ q (q ^ 2) n

/-- The deformed left summand before `τ → 0`. -/
noncomputable def deformedLeftTerm (b q τ : ℂ) (n : ℕ) : ℂ :=
  scaledSquarePoch q τ n *
      RNotes.Upstream.finiteQPoch b q n /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The deformed left series. -/
noncomputable def deformedLeftSeries (b q τ : ℂ) : ℂ :=
  ∑' n : ℕ, deformedLeftTerm b q τ n

/-- The deformed even summand before `τ → 0`. -/
noncomputable def deformedEvenTerm (b q τ : ℂ) (m : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch τ (q ^ 2) m * b ^ (2 * m) /
    (RNotes.Upstream.finiteQPoch q q (2 * m) *
      RNotes.Upstream.finiteQPoch (-q) (q ^ 2) m)

/-- The deformed even series. -/
noncomputable def deformedEvenSeries (b q τ : ℂ) : ℂ :=
  ∑' m : ℕ, deformedEvenTerm b q τ m

/-- The deformed odd summand before `τ → 0`. -/
noncomputable def deformedOddTerm (b q τ : ℂ) (m : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (τ * q) (q ^ 2) m *
      b ^ (2 * m + 1) /
    (RNotes.Upstream.finiteQPoch q q (2 * m + 1) *
      RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 2) m)

/-- The deformed odd series. -/
noncomputable def deformedOddSeries (b q τ : ℂ) : ℂ :=
  ∑' m : ℕ, deformedOddTerm b q τ m

/-- The maximum controlling the auxiliary radius is below one. -/
theorem auxiliaryMaximum_lt_one (b q : ℂ)
    (hq : sourceDomain q) (hb : ‖b‖ < 1) :
    auxiliaryMaximum b q < 1 := by
  rw [auxiliaryMaximum]
  exact max_lt hq (pow_lt_one₀ (norm_nonneg b) hb (by norm_num))

/-- The auxiliary radius is positive. -/
theorem auxiliaryRadius_pos (b q : ℂ)
    (hq : sourceDomain q) (hb : ‖b‖ < 1) :
    0 < auxiliaryRadius b q := by
  rw [auxiliaryRadius]
  linarith [auxiliaryMaximum_lt_one b q hq hb]

/-- The auxiliary radius is less than one. -/
theorem auxiliaryRadius_lt_one (b q : ℂ)
    (_hq : sourceDomain q) (_hb : ‖b‖ < 1) :
    auxiliaryRadius b q < 1 := by
  have hM0 : 0 ≤ auxiliaryMaximum b q := by
    rw [auxiliaryMaximum]
    exact le_max_of_le_left (norm_nonneg q)
  rw [auxiliaryRadius]
  linarith

/-- The scaled-polynomial ratio is below one. -/
theorem auxiliaryRadius_add_norm_q_lt_one (b q : ℂ)
    (hq : sourceDomain q) (hb : ‖b‖ < 1) :
    auxiliaryRadius b q + ‖q‖ < 1 := by
  have hqM : ‖q‖ ≤ auxiliaryMaximum b q := by
    rw [auxiliaryMaximum]
    exact le_max_left _ _
  rw [auxiliaryRadius]
  linarith [auxiliaryMaximum_lt_one b q hq hb]

/-- The even/odd geometric ratio is below one. -/
theorem one_add_auxiliaryRadius_mul_norm_b_sq_lt_one
    (b q : ℂ) (hq : sourceDomain q) (hb : ‖b‖ < 1) :
    (1 + auxiliaryRadius b q) * ‖b‖ ^ 2 < 1 := by
  let M := auxiliaryMaximum b q
  have hM0 : 0 ≤ M := by
    dsimp [M, auxiliaryMaximum]
    exact le_max_of_le_left (norm_nonneg q)
  have hM1 : M < 1 := auxiliaryMaximum_lt_one b q hq hb
  have hbM : ‖b‖ ^ 2 ≤ M := by
    dsimp [M, auxiliaryMaximum]
    exact le_max_right _ _
  have hfactor : 0 ≤ 1 + auxiliaryRadius b q := by
    linarith [auxiliaryRadius_pos b q hq hb]
  have hle :
      (1 + auxiliaryRadius b q) * ‖b‖ ^ 2 ≤
        (1 + auxiliaryRadius b q) * M :=
    mul_le_mul_of_nonneg_left hbM hfactor
  have hrho : auxiliaryRadius b q = (1 - M) / 2 := by
    rfl
  rw [hrho] at hle ⊢
  nlinarith [mul_pos (sub_pos.mpr hM1) (by linarith : 0 < 2 - M)]

/-- The norm of the auxiliary complex scale is its real radius. -/
theorem norm_auxiliaryScale (b q : ℂ)
    (hq : sourceDomain q) (hb : ‖b‖ < 1) :
    ‖auxiliaryScale b q‖ = auxiliaryRadius b q := by
  rw [auxiliaryScale, Complex.norm_real, Real.norm_of_nonneg]
  exact (auxiliaryRadius_pos b q hq hb).le

/-- Every auxiliary parameter has norm at most the radius. -/
theorem norm_auxiliaryParameter_le (b q : ℂ)
    (hq : sourceDomain q) (hb : ‖b‖ < 1) (N : ℕ) :
    ‖auxiliaryParameter b q N‖ ≤ auxiliaryRadius b q := by
  rw [auxiliaryParameter, norm_mul, norm_pow,
    norm_auxiliaryScale b q hq hb]
  have hq2 := Heine.norm_sq_lt_one q hq
  have hpow : ‖q ^ 2‖ ^ N ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le
  simpa using mul_le_mul_of_nonneg_left hpow
    (auxiliaryRadius_pos b q hq hb).le

/-- Every auxiliary parameter lies in the open unit disk. -/
theorem norm_auxiliaryParameter_lt_one (b q : ℂ)
    (hq : sourceDomain q) (hb : ‖b‖ < 1) (N : ℕ) :
    ‖auxiliaryParameter b q N‖ < 1 :=
  (norm_auxiliaryParameter_le b q hq hb N).trans_lt
    (auxiliaryRadius_lt_one b q hq hb)

/-- The auxiliary parameters are nonzero when `q` is nonzero. -/
theorem auxiliaryParameter_ne_zero (b q : ℂ)
    (hq : sourceDomain q) (hb : ‖b‖ < 1)
    (hq0 : q ≠ 0) (N : ℕ) :
    auxiliaryParameter b q N ≠ 0 := by
  apply mul_ne_zero
  · rw [auxiliaryScale]
    exact_mod_cast ne_of_gt (auxiliaryRadius_pos b q hq hb)
  · exact pow_ne_zero N (pow_ne_zero 2 hq0)

/-- The auxiliary parameters tend to zero. -/
theorem tendsto_auxiliaryParameter_zero (b q : ℂ)
    (hq : sourceDomain q) :
    Tendsto (auxiliaryParameter b q) atTop (𝓝 0) := by
  have ht :
      Tendsto
        (fun N : ℕ => auxiliaryScale b q * (q ^ 2) ^ N)
        atTop (𝓝 (auxiliaryScale b q * 0)) :=
    tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (Heine.norm_sq_lt_one q hq))
  first | exact ht | (have hsimpa_aux := ht; simp [auxiliaryParameter] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := ht; simp [auxiliaryParameter] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [auxiliaryParameter] using ht

/--
Away from `τ=0`, the singular q-Pochhammer factor times `τ^n` equals its
polynomial form.
-/
theorem finitePoch_mul_pow_eq_scaledSquarePoch
    (q τ : ℂ) (hτ : τ ≠ 0) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (-q / τ) (q ^ 2) n * τ ^ n =
      scaledSquarePoch q τ n := by
  simpa [scaledSquarePoch] using
    Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
      τ q (q ^ 2) hτ n

/-- At `τ=0`, the scaled product is `q^(n²)`. -/
theorem scaledSquarePoch_zero (q : ℂ) (n : ℕ) :
    scaledSquarePoch q 0 n = q ^ (n ^ 2) := by
  induction n with
  | zero =>
      simp [scaledSquarePoch, Entry_1_3_2.scaledFinitePoch]
  | succ n ih =>
      rw [scaledSquarePoch,
        Entry_1_3_2.scaledFinitePoch_succ]
      rw [zero_add, ← scaledSquarePoch]
      rw [ih]
      have hsquare : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by
        ring
      rw [hsquare, pow_add, pow_add, pow_one, ← pow_mul]
      ring

/-- The specialized parity-Heine left term is the polynomial deformation. -/
theorem parityHeine_leftTerm_eq (b q τ : ℂ)
    (hτ : τ ≠ 0) (n : ℕ) :
    ParityHeine.leftTerm (-q / τ) b 0 q τ n =
      deformedLeftTerm b q τ n := by
  unfold ParityHeine.leftTerm deformedLeftTerm
  rw [Entry_1_3_2.finiteQPoch_zero_parameter]
  simp only [mul_one]
  have hscaled := finitePoch_mul_pow_eq_scaledSquarePoch q τ hτ n
  calc
    RNotes.Upstream.finiteQPoch (-q / τ) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch b q n /
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          τ ^ n =
        (RNotes.Upstream.finiteQPoch (-q / τ) (q ^ 2) n * τ ^ n) *
          RNotes.Upstream.finiteQPoch b q n /
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
      ring
    _ = deformedLeftTerm b q τ n := by
      rw [hscaled]
      rfl

/-- The specialized even term is its finite-product deformation. -/
theorem parityHeine_evenTerm_eq (b q τ : ℂ)
    (hτ : τ ≠ 0) (m : ℕ) :
    ParityHeine.evenTerm (-q / τ) b 0 q τ m =
      deformedEvenTerm b q τ m := by
  have hproduct : (-q / τ) * τ = -q := by
    field_simp [hτ]
  unfold ParityHeine.evenTerm deformedEvenTerm
  rw [hproduct]
  simp [Entry_1_3_2.finiteQPoch_zero_parameter]
  ring

/-- The specialized odd term is its finite-product deformation. -/
theorem parityHeine_oddTerm_eq (b q τ : ℂ)
    (hτ : τ ≠ 0) (m : ℕ) :
    ParityHeine.oddTerm (-q / τ) b 0 q τ m =
      deformedOddTerm b q τ m := by
  have hproduct : (-q / τ) * τ * q = -q ^ 2 := by
    field_simp [hτ]
  unfold ParityHeine.oddTerm deformedOddTerm
  rw [hproduct]
  simp [Entry_1_3_2.finiteQPoch_zero_parameter]
  ring

/-- The whole specialized left series is its deformation. -/
theorem parityHeine_leftSeries_eq (b q τ : ℂ) (hτ : τ ≠ 0) :
    ParityHeine.leftSeries (-q / τ) b 0 q τ =
      deformedLeftSeries b q τ := by
  apply tsum_congr
  exact parityHeine_leftTerm_eq b q τ hτ

/-- The whole specialized even series is its deformation. -/
theorem parityHeine_evenSeries_eq (b q τ : ℂ) (hτ : τ ≠ 0) :
    ParityHeine.evenSeries (-q / τ) b 0 q τ =
      deformedEvenSeries b q τ := by
  apply tsum_congr
  exact parityHeine_evenTerm_eq b q τ hτ

/-- The whole specialized odd series is its deformation. -/
theorem parityHeine_oddSeries_eq (b q τ : ℂ) (hτ : τ ≠ 0) :
    ParityHeine.oddSeries (-q / τ) b 0 q τ =
      deformedOddSeries b q τ := by
  apply tsum_congr
  exact parityHeine_oddTerm_eq b q τ hτ

/-! ## Dominated convergence in the singular limit -/

/-- Fixed coefficient in the deformed left summand. -/
noncomputable def leftCoefficient (b q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch b q n *
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹

/-- Fixed coefficient in the deformed even summand. -/
noncomputable def evenCoefficient (q : ℂ) (m : ℕ) : ℂ :=
  (RNotes.Upstream.finiteQPoch q q (2 * m) *
    RNotes.Upstream.finiteQPoch (-q) (q ^ 2) m)⁻¹

/-- Fixed coefficient in the deformed odd summand. -/
noncomputable def oddCoefficient (q : ℂ) (m : ℕ) : ℂ :=
  (RNotes.Upstream.finiteQPoch q q (2 * m + 1) *
    RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 2) m)⁻¹

/-- The deformed left term is a varying polynomial times a fixed coefficient. -/
theorem deformedLeftTerm_eq (b q τ : ℂ) (n : ℕ) :
    deformedLeftTerm b q τ n =
      scaledSquarePoch q τ n * leftCoefficient b q n := by
  unfold deformedLeftTerm leftCoefficient
  rw [div_eq_mul_inv]
  ring

/-- The deformed even term separates into its varying and fixed factors. -/
theorem deformedEvenTerm_eq (b q τ : ℂ) (m : ℕ) :
    deformedEvenTerm b q τ m =
      RNotes.Upstream.finiteQPoch τ (q ^ 2) m *
        b ^ (2 * m) * evenCoefficient q m := by
  unfold deformedEvenTerm evenCoefficient
  rw [div_eq_mul_inv]

/-- The deformed odd term separates into its varying and fixed factors. -/
theorem deformedOddTerm_eq (b q τ : ℂ) (m : ℕ) :
    deformedOddTerm b q τ m =
      RNotes.Upstream.finiteQPoch (τ * q) (q ^ 2) m *
        b ^ (2 * m + 1) * oddCoefficient q m := by
  unfold deformedOddTerm oddCoefficient
  rw [div_eq_mul_inv]

/-- The limiting left term has the same fixed coefficient. -/
theorem parityLeftTerm_eq (b q : ℂ) (n : ℕ) :
    parityLeftTerm b q n =
      q ^ (n ^ 2) * leftCoefficient b q n := by
  unfold parityLeftTerm leftCoefficient
  rw [div_eq_mul_inv]
  ring

/-- The limiting even term has the same fixed coefficient. -/
theorem parityEvenTerm_eq (b q : ℂ) (m : ℕ) :
    parityEvenTerm b q m =
      b ^ (2 * m) * evenCoefficient q m := by
  unfold parityEvenTerm evenCoefficient
  rw [div_eq_mul_inv]

/-- The limiting odd term has the same fixed coefficient. -/
theorem parityOddTerm_eq (b q : ℂ) (m : ℕ) :
    parityOddTerm b q m =
      b ^ (2 * m + 1) * oddCoefficient q m := by
  unfold parityOddTerm oddCoefficient
  rw [div_eq_mul_inv]

/-- The polynomial deformation converges pointwise. -/
theorem tendsto_scaledSquarePoch (b q : ℂ)
    (hq : sourceDomain q) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        scaledSquarePoch q (auxiliaryParameter b q N) n)
      atTop (𝓝 (q ^ (n ^ 2))) := by
  rw [← scaledSquarePoch_zero q n]
  unfold scaledSquarePoch Entry_1_3_2.scaledFinitePoch
  apply tendsto_finset_prod (Finset.range n)
  intro k _hk
  convert
    (tendsto_auxiliaryParameter_zero b q hq).add_const
      (q * (q ^ 2) ^ k) using 1 <;> (try rfl)

/-- A finite q-Pochhammer whose parameter tends to zero tends to one. -/
theorem tendsto_finite_auxiliaryPoch (b q d : ℂ)
    (hq : sourceDomain q) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        RNotes.Upstream.finiteQPoch
          (auxiliaryParameter b q N * d) (q ^ 2) n)
      atTop (𝓝 1) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [show (1 : ℂ) = 1 * 1 by ring]
      apply ih.mul
      have ht :=
        (tendsto_auxiliaryParameter_zero b q hq).mul_const
          (d * (q ^ 2) ^ n)
      simpa [mul_assoc] using tendsto_const_nhds.sub ht

/-- Pointwise convergence of the deformed left term. -/
theorem tendsto_deformedLeftTerm (b q : ℂ)
    (hq : sourceDomain q) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        deformedLeftTerm b q (auxiliaryParameter b q N) n)
      atTop (𝓝 (parityLeftTerm b q n)) := by
  rw [parityLeftTerm_eq]
  simpa [deformedLeftTerm_eq] using
    (tendsto_scaledSquarePoch b q hq n).mul_const
      (leftCoefficient b q n)

/-- Pointwise convergence of the deformed even term. -/
theorem tendsto_deformedEvenTerm (b q : ℂ)
    (hq : sourceDomain q) (m : ℕ) :
    Tendsto
      (fun N : ℕ =>
        deformedEvenTerm b q (auxiliaryParameter b q N) m)
      atTop (𝓝 (parityEvenTerm b q m)) := by
  rw [parityEvenTerm_eq]
  have ht := tendsto_finite_auxiliaryPoch b q 1 hq m
  simpa [deformedEvenTerm_eq] using
    (ht.mul_const (b ^ (2 * m))).mul_const (evenCoefficient q m)

/-- Pointwise convergence of the deformed odd term. -/
theorem tendsto_deformedOddTerm (b q : ℂ)
    (hq : sourceDomain q) (m : ℕ) :
    Tendsto
      (fun N : ℕ =>
        deformedOddTerm b q (auxiliaryParameter b q N) m)
      atTop (𝓝 (parityOddTerm b q m)) := by
  rw [parityOddTerm_eq]
  have ht := tendsto_finite_auxiliaryPoch b q q hq m
  simpa [deformedOddTerm_eq, mul_assoc] using
    (ht.mul_const (b ^ (2 * m + 1))).mul_const
      (oddCoefficient q m)

/-- Uniform bound for the polynomial deformation. -/
theorem norm_scaledSquarePoch_auxiliary_le (b q : ℂ)
    (hq : sourceDomain q) (hb : ‖b‖ < 1)
    (N n : ℕ) :
    ‖scaledSquarePoch q (auxiliaryParameter b q N) n‖ ≤
      (auxiliaryRadius b q + ‖q‖) ^ n := by
  have hbound :=
    Entry_1_3_2.norm_scaledFinitePoch_le_general
      (auxiliaryParameter b q N) q (q ^ 2)
      (Heine.norm_sq_lt_one q hq) n
  change
    ‖Entry_1_3_2.scaledFinitePoch
        (auxiliaryParameter b q N) q (q ^ 2) n‖ ≤
      (auxiliaryRadius b q + ‖q‖) ^ n
  exact hbound.trans
    (pow_le_pow_left₀ (by positivity)
      (add_le_add
        (norm_auxiliaryParameter_le b q hq hb N) le_rfl) n)

/-- Uniform exponential bound for a varying finite q-Pochhammer. -/
theorem norm_finite_auxiliaryPoch_le (b q d : ℂ)
    (hq : sourceDomain q) (hb : ‖b‖ < 1)
    (hd : ‖d‖ ≤ 1) (N m : ℕ) :
    ‖RNotes.Upstream.finiteQPoch
        (auxiliaryParameter b q N * d) (q ^ 2) m‖ ≤
      (1 + auxiliaryRadius b q) ^ m := by
  have heq :
      RNotes.Upstream.finiteQPoch
          (auxiliaryParameter b q N * d) (q ^ 2) m =
        Entry_1_3_2.scaledFinitePoch
          1 (-(auxiliaryParameter b q N * d)) (q ^ 2) m := by
    simpa using
      Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
        1 (-(auxiliaryParameter b q N * d)) (q ^ 2)
        (one_ne_zero : (1 : ℂ) ≠ 0) m
  have hbound :=
    Entry_1_3_2.norm_scaledFinitePoch_le_general
      1 (-(auxiliaryParameter b q N * d)) (q ^ 2)
      (Heine.norm_sq_lt_one q hq) m
  rw [heq]
  rw [norm_neg, norm_one, norm_mul] at hbound
  have hparameter :
      ‖auxiliaryParameter b q N‖ * ‖d‖ ≤
        auxiliaryRadius b q := by
    calc
      _ ≤ ‖auxiliaryParameter b q N‖ * 1 :=
        mul_le_mul_of_nonneg_left hd (norm_nonneg _)
      _ = ‖auxiliaryParameter b q N‖ := by ring
      _ ≤ auxiliaryRadius b q :=
        norm_auxiliaryParameter_le b q hq hb N
  exact hbound.trans
    (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl hparameter) m)

/-- The fixed left coefficients are uniformly bounded. -/
theorem exists_leftCoefficient_norm_bound (b q : ℂ)
    (hq : sourceDomain q) :
    ∃ C : ℝ, ∀ n : ℕ, ‖leftCoefficient b q n‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ :=
    Entry_1_4_3.exists_finiteQPoch_norm_bound b q hq
  have hq2 := Heine.norm_sq_lt_one q hq
  have hinf :
      qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q ^ 2) (q ^ 2) hq2 hq2
  obtain ⟨C₂, hC₂⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2 hinf
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (RNotes.Upstream.finiteQPoch b q 0)).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)⁻¹).trans
      (hC₂ 0)
  refine ⟨C₁ * C₂, ?_⟩
  intro n
  rw [leftCoefficient, norm_mul]
  exact mul_le_mul (hC₁ n) (hC₂ n) (norm_nonneg _) hC₁0

/-- The fixed even coefficients are uniformly bounded. -/
theorem exists_evenCoefficient_norm_bound (q : ℂ)
    (hq : sourceDomain q) :
    ∃ C : ℝ, ∀ m : ℕ, ‖evenCoefficient q m‖ ≤ C := by
  have hq2 := Heine.norm_sq_lt_one q hq
  obtain ⟨C₁, hC₁⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
      (eulerPochhammerInfinity_ne_zero q hq)
  have hneg :
      qPochhammerInfinity (-q) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q) (q ^ 2) (by first | exact hq | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [sourceDomain] using hq ) hq2
  obtain ⟨C₂, hC₂⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-q) (q ^ 2) hq2 hneg
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (RNotes.Upstream.finiteQPoch q q 0)⁻¹).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (-q) (q ^ 2) 0)⁻¹).trans
      (hC₂ 0)
  refine ⟨C₁ * C₂, ?_⟩
  intro m
  rw [evenCoefficient, mul_inv_rev, norm_mul]
  calc
    _ ≤ C₂ * C₁ :=
      mul_le_mul (hC₂ m) (hC₁ (2 * m)) (norm_nonneg _) hC₂0
    _ = C₁ * C₂ := by ring

/-- The fixed odd coefficients are uniformly bounded. -/
theorem exists_oddCoefficient_norm_bound (q : ℂ)
    (hq : sourceDomain q) :
    ∃ C : ℝ, ∀ m : ℕ, ‖oddCoefficient q m‖ ≤ C := by
  have hq2 := Heine.norm_sq_lt_one q hq
  obtain ⟨C₁, hC₁⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
      (eulerPochhammerInfinity_ne_zero q hq)
  have hneg :
      qPochhammerInfinity (-q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q ^ 2) (q ^ 2) (by simpa using hq2) hq2
  obtain ⟨C₂, hC₂⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-q ^ 2) (q ^ 2) hq2 hneg
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (RNotes.Upstream.finiteQPoch q q 0)⁻¹).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 2) 0)⁻¹).trans
      (hC₂ 0)
  refine ⟨C₁ * C₂, ?_⟩
  intro m
  rw [oddCoefficient, mul_inv_rev, norm_mul]
  calc
    _ ≤ C₂ * C₁ :=
      mul_le_mul (hC₂ m) (hC₁ (2 * m + 1))
        (norm_nonneg _) hC₂0
    _ = C₁ * C₂ := by ring

/-- Dominated convergence for the deformed left series. -/
theorem tendsto_deformedLeftSeries (b q : ℂ)
    (hq : sourceDomain q) (hb : ‖b‖ < 1) :
    Tendsto
      (fun N : ℕ =>
        deformedLeftSeries b q (auxiliaryParameter b q N))
      atTop (𝓝 (parityLeftSeries b q)) := by
  obtain ⟨C, hC⟩ := exists_leftCoefficient_norm_bound b q hq
  let r : ℝ := auxiliaryRadius b q + ‖q‖
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact add_nonneg (auxiliaryRadius_pos b q hq hb).le (norm_nonneg q)
  have hr1 : r < 1 :=
    auxiliaryRadius_add_norm_q_lt_one b q hq hb
  have hbound : Summable (fun n : ℕ => C * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖deformedLeftTerm b q
            (auxiliaryParameter b q N) n‖ ≤ C * r ^ n := by
    apply Eventually.of_forall
    intro N n
    rw [deformedLeftTerm_eq, norm_mul]
    calc
      _ ≤ r ^ n * C :=
        mul_le_mul
          (norm_scaledSquarePoch_auxiliary_le b q hq hb N n)
          (hC n) (norm_nonneg _) (pow_nonneg hr0 n)
      _ = C * r ^ n := by ring
  have ht :=
    tendsto_tsum_of_dominated_convergence hbound
      (tendsto_deformedLeftTerm b q hq) hdominated
  simpa [deformedLeftSeries, parityLeftSeries] using ht

/-- Dominated convergence for the deformed even series. -/
theorem tendsto_deformedEvenSeries (b q : ℂ)
    (hq : sourceDomain q) (hb : ‖b‖ < 1) :
    Tendsto
      (fun N : ℕ =>
        deformedEvenSeries b q (auxiliaryParameter b q N))
      atTop (𝓝 (parityEvenSeries b q)) := by
  obtain ⟨C, hC⟩ := exists_evenCoefficient_norm_bound q hq
  let r : ℝ := (1 + auxiliaryRadius b q) * ‖b‖ ^ 2
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact mul_nonneg
      (by linarith [auxiliaryRadius_pos b q hq hb])
      (sq_nonneg ‖b‖)
  have hr1 : r < 1 :=
    one_add_auxiliaryRadius_mul_norm_b_sq_lt_one b q hq hb
  have hbound : Summable (fun m : ℕ => C * r ^ m) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ m : ℕ,
        ‖deformedEvenTerm b q
            (auxiliaryParameter b q N) m‖ ≤ C * r ^ m := by
    apply Eventually.of_forall
    intro N m
    rw [deformedEvenTerm_eq, norm_mul, norm_mul, norm_pow]
    have hfinite :
        ‖RNotes.Upstream.finiteQPoch
            (auxiliaryParameter b q N) (q ^ 2) m‖ ≤
          (1 + auxiliaryRadius b q) ^ m := by
      simpa only [mul_one] using
        norm_finite_auxiliaryPoch_le b q 1 hq hb
          (by simp) N m
    calc
      _ = ‖RNotes.Upstream.finiteQPoch
              (auxiliaryParameter b q N) (q ^ 2) m‖ *
            (‖b‖ ^ (2 * m) * ‖evenCoefficient q m‖) := by
        ring
      _ ≤ (1 + auxiliaryRadius b q) ^ m *
            (‖b‖ ^ (2 * m) * C) :=
        mul_le_mul
          hfinite
          (mul_le_mul_of_nonneg_left (hC m)
            (pow_nonneg (norm_nonneg b) (2 * m)))
          (mul_nonneg (pow_nonneg (norm_nonneg b) (2 * m))
            (norm_nonneg (evenCoefficient q m)))
          (pow_nonneg
            (by linarith [auxiliaryRadius_pos b q hq hb]) m)
      _ = C * r ^ m := by
        dsimp [r]
        rw [mul_pow, ← pow_mul]
        ring
  have ht :=
    tendsto_tsum_of_dominated_convergence hbound
      (tendsto_deformedEvenTerm b q hq) hdominated
  simpa [deformedEvenSeries, parityEvenSeries] using ht

/-- Dominated convergence for the deformed odd series. -/
theorem tendsto_deformedOddSeries (b q : ℂ)
    (hq : sourceDomain q) (hb : ‖b‖ < 1) :
    Tendsto
      (fun N : ℕ =>
        deformedOddSeries b q (auxiliaryParameter b q N))
      atTop (𝓝 (parityOddSeries b q)) := by
  obtain ⟨C, hC⟩ := exists_oddCoefficient_norm_bound q hq
  let r : ℝ := (1 + auxiliaryRadius b q) * ‖b‖ ^ 2
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact mul_nonneg
      (by linarith [auxiliaryRadius_pos b q hq hb])
      (sq_nonneg ‖b‖)
  have hr1 : r < 1 :=
    one_add_auxiliaryRadius_mul_norm_b_sq_lt_one b q hq hb
  have hbound : Summable (fun m : ℕ => (C * ‖b‖) * r ^ m) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left (C * ‖b‖)
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ m : ℕ,
        ‖deformedOddTerm b q
            (auxiliaryParameter b q N) m‖ ≤
          (C * ‖b‖) * r ^ m := by
    apply Eventually.of_forall
    intro N m
    rw [deformedOddTerm_eq, norm_mul, norm_mul, norm_pow]
    calc
      _ = ‖RNotes.Upstream.finiteQPoch
              (auxiliaryParameter b q N * q) (q ^ 2) m‖ *
            (‖b‖ ^ (2 * m + 1) * ‖oddCoefficient q m‖) := by
        ring
      _ ≤ (1 + auxiliaryRadius b q) ^ m *
            (‖b‖ ^ (2 * m + 1) * C) :=
        mul_le_mul
          (norm_finite_auxiliaryPoch_le b q q hq hb hq.le N m)
          (mul_le_mul_of_nonneg_left (hC m)
            (pow_nonneg (norm_nonneg b) (2 * m + 1)))
          (mul_nonneg (pow_nonneg (norm_nonneg b) (2 * m + 1))
            (norm_nonneg (oddCoefficient q m)))
          (pow_nonneg
            (by linarith [auxiliaryRadius_pos b q hq hb]) m)
      _ = (C * ‖b‖) * r ^ m := by
        dsimp [r]
        rw [mul_pow, pow_add, pow_one, ← pow_mul]
        ring
  have ht :=
    tendsto_tsum_of_dominated_convergence hbound
      (tendsto_deformedOddTerm b q hq) hdominated
  simpa [deformedOddSeries, parityOddSeries] using ht

/-! ## Specialization of Theorem 1.2.2 and passage to the limit -/

/-- The zero parameter has admissible finite q-Pochhammer prefixes. -/
theorem zero_denominatorAdmissible (q : ℂ) :
    ParityHeine.DenominatorAdmissible 0 q := by
  intro n
  simp [Entry_1_3_2.finiteQPoch_zero_parameter]

/-- The two fixed transformed denominators are admissible. -/
theorem transformedDenominators (q : ℂ) (hq : sourceDomain q) :
    ParityHeine.DenominatorAdmissible (-q) (q ^ 2) ∧
      ParityHeine.DenominatorAdmissible (-q ^ 2) (q ^ 2) := by
  have hq2 := Heine.norm_sq_lt_one q hq
  constructor
  · exact denominatorAdmissible_of_norm_lt_one (-q) (q ^ 2)
      (by first | exact hq | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [sourceDomain] using hq ) hq2
  · exact denominatorAdmissible_of_norm_lt_one (-q ^ 2) (q ^ 2)
      (by simpa using hq2) hq2

/--
At each nonzero auxiliary parameter, Theorem 1.2.2 is exactly the equality
between the three deformed series.
-/
theorem deformed_parity_identity (b q : ℂ)
    (hq : sourceDomain q) (hb : ‖b‖ < 1) (hb0 : b ≠ 0)
    (hq0 : q ≠ 0) (N : ℕ) :
    qPochhammerInfinity (auxiliaryParameter b q N) (q ^ 2) *
        qPochhammerInfinity
          (auxiliaryParameter b q N * q) (q ^ 2) *
        deformedLeftSeries b q (auxiliaryParameter b q N) =
      qPochhammerInfinity b q *
        (qPochhammerInfinity (-q) (q ^ 2) *
            qPochhammerInfinity
              (auxiliaryParameter b q N * q) (q ^ 2) *
            deformedEvenSeries b q (auxiliaryParameter b q N) +
          qPochhammerInfinity (-q ^ 2) (q ^ 2) *
            qPochhammerInfinity
              (auxiliaryParameter b q N) (q ^ 2) *
            deformedOddSeries b q (auxiliaryParameter b q N)) := by
  let τ := auxiliaryParameter b q N
  have hτ : τ ≠ 0 :=
    auxiliaryParameter_ne_zero b q hq hb hq0 N
  have ht : ‖τ‖ < 1 :=
    norm_auxiliaryParameter_lt_one b q hq hb N
  have hproducts :
      (-q / τ) * τ = -q ∧ (-q / τ) * τ * q = -q ^ 2 := by
    constructor
    · field_simp [hτ]
    · field_simp [hτ]
  have hden := transformedDenominators q hq
  have hat :
      ParityHeine.DenominatorAdmissible
        ((-q / τ) * τ) (q ^ 2) := by
    simpa [hproducts.1] using hden.1
  have hatq :
      ParityHeine.DenominatorAdmissible
        ((-q / τ) * τ * q) (q ^ 2) := by
    simpa [hproducts.2] using hden.2
  have htrans :=
    ParityHeine.transformation_crossMultiplied
      (-q / τ) b 0 q τ hq hb hb0 ht
      (zero_denominatorAdmissible q) hat hatq
  have hnegq : -q * q = -q ^ 2 := by ring
  rw [hproducts.1, hnegq,
    parityHeine_leftSeries_eq b q τ hτ,
    parityHeine_evenSeries_eq b q τ hτ,
    parityHeine_oddSeries_eq b q τ hτ] at htrans
  simpa [τ, qPochhammerInfinity, qPochhammerFactor] using htrans

/-- The first varying infinite product tends to one. -/
theorem tendsto_auxiliaryProduct_one (b q : ℂ)
    (hq : sourceDomain q) :
    Tendsto
      (fun N : ℕ =>
        qPochhammerInfinity
          (auxiliaryParameter b q N) (q ^ 2))
      atTop (𝓝 1) := by
  have hq2 := Heine.norm_sq_lt_one q hq
  simpa [auxiliaryParameter] using
    tendsto_qPochhammerInfinity_parameter_qpow
      (auxiliaryScale b q) (q ^ 2) hq2

/-- The second varying infinite product also tends to one. -/
theorem tendsto_auxiliaryProduct_mul_q_one (b q : ℂ)
    (hq : sourceDomain q) :
    Tendsto
      (fun N : ℕ =>
        qPochhammerInfinity
          (auxiliaryParameter b q N * q) (q ^ 2))
      atTop (𝓝 1) := by
  have hq2 := Heine.norm_sq_lt_one q hq
  have ht :=
    tendsto_qPochhammerInfinity_parameter_qpow
      (auxiliaryScale b q * q) (q ^ 2) hq2
  have hrearrange (N : ℕ) :
      auxiliaryParameter b q N * q =
        (auxiliaryScale b q * q) * (q ^ 2) ^ N := by
    rw [auxiliaryParameter]
    ring
  simpa [hrearrange] using ht

/--
The singular limit of Theorem 1.2.2 gives the even/odd decomposition used
in equation (1.4.2), on its genuine convergence domain `‖b‖ < 1`.
-/
theorem limitingParityTransformation (b q : ℂ)
    (hq : sourceDomain q) (hb : ‖b‖ < 1)
    (hb0 : b ≠ 0) (hq0 : q ≠ 0) :
    parityLeftSeries b q =
      qPochhammerInfinity b q *
        (qPochhammerInfinity (-q) (q ^ 2) *
            parityEvenSeries b q +
          qPochhammerInfinity (-q ^ 2) (q ^ 2) *
            parityOddSeries b q) := by
  have hequality (N : ℕ) :=
    deformed_parity_identity b q hq hb hb0 hq0 N
  have hleft :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity
              (auxiliaryParameter b q N) (q ^ 2) *
            qPochhammerInfinity
              (auxiliaryParameter b q N * q) (q ^ 2) *
            deformedLeftSeries b q (auxiliaryParameter b q N))
        atTop (𝓝 (parityLeftSeries b q)) := by
    have ht :=
      ((tendsto_auxiliaryProduct_one b q hq).mul
        (tendsto_auxiliaryProduct_mul_q_one b q hq)).mul
        (tendsto_deformedLeftSeries b q hq hb)
    simpa using ht
  have heven :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity (-q) (q ^ 2) *
            qPochhammerInfinity
              (auxiliaryParameter b q N * q) (q ^ 2) *
            deformedEvenSeries b q (auxiliaryParameter b q N))
        atTop
        (𝓝
          (qPochhammerInfinity (-q) (q ^ 2) *
            parityEvenSeries b q)) := by
    have hconst :
        Tendsto
          (fun _ : ℕ => qPochhammerInfinity (-q) (q ^ 2))
          atTop (𝓝 (qPochhammerInfinity (-q) (q ^ 2))) :=
      tendsto_const_nhds
    have ht :=
      (hconst.mul
        (tendsto_auxiliaryProduct_mul_q_one b q hq)).mul
        (tendsto_deformedEvenSeries b q hq hb)
    simpa using ht
  have hodd :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity (-q ^ 2) (q ^ 2) *
            qPochhammerInfinity
              (auxiliaryParameter b q N) (q ^ 2) *
            deformedOddSeries b q (auxiliaryParameter b q N))
        atTop
        (𝓝
          (qPochhammerInfinity (-q ^ 2) (q ^ 2) *
            parityOddSeries b q)) := by
    have hconst :
        Tendsto
          (fun _ : ℕ => qPochhammerInfinity (-q ^ 2) (q ^ 2))
          atTop (𝓝 (qPochhammerInfinity (-q ^ 2) (q ^ 2))) :=
      tendsto_const_nhds
    have ht :=
      (hconst.mul
        (tendsto_auxiliaryProduct_one b q hq)).mul
        (tendsto_deformedOddSeries b q hq hb)
    simpa using ht
  have hright :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity b q *
            (qPochhammerInfinity (-q) (q ^ 2) *
                qPochhammerInfinity
                  (auxiliaryParameter b q N * q) (q ^ 2) *
                deformedEvenSeries b q (auxiliaryParameter b q N) +
              qPochhammerInfinity (-q ^ 2) (q ^ 2) *
                qPochhammerInfinity
                  (auxiliaryParameter b q N) (q ^ 2) *
                deformedOddSeries b q (auxiliaryParameter b q N)))
        atTop
        (𝓝
          (qPochhammerInfinity b q *
            (qPochhammerInfinity (-q) (q ^ 2) *
                parityEvenSeries b q +
              qPochhammerInfinity (-q ^ 2) (q ^ 2) *
                parityOddSeries b q))) :=
    tendsto_const_nhds.mul (heven.add hodd)
  exact tendsto_nhds_unique
    (hleft.congr' (Eventually.of_forall hequality)) hright

/-! ## Equation (1.4.2) on the local convergence disk -/

/-- The left source series is the parity-transformation series at `b=a*q`. -/
theorem leftSeries_eq_parityLeftSeries (a q : ℂ) :
    leftSeries a q = parityLeftSeries (a * q) q := by
  apply tsum_congr
  intro n
  rfl

/-- Elementary quotient algebra used after the product factorizations. -/
theorem quotient_split_algebra
    (x w p y z E O : ℂ) (hy : y ≠ 0) (hz : z ≠ 0)
    (hp : x * w = p) :
    x / (y * z) * (w * (y * E + z * O)) =
      p / z * E + p / y * O := by
  rw [← hp]
  field_simp [hy, hz]

/--
After multiplication by the printed product quotient, the parity
transformation becomes equation (1.4.2).
-/
theorem localParityDecomposition (a q : ℂ)
    (hq : sourceDomain q) (haq : ‖a * q‖ < 1)
    (ha0 : a ≠ 0) (hq0 : q ≠ 0) :
    qPochhammerInfinity (-a * q) q /
          qPochhammerInfinity (-q) q *
        leftSeries a q =
      qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) /
            qPochhammerInfinity (-q ^ 2) (q ^ 2) *
          parityEvenSeries (a * q) q +
        qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) /
            qPochhammerInfinity (-q) (q ^ 2) *
          parityOddSeries (a * q) q := by
  have hb0 : a * q ≠ 0 := mul_ne_zero ha0 hq0
  have hparity :=
    limitingParityTransformation (a * q) q hq haq hb0 hq0
  have hmul :=
    congrArg
      (fun z : ℂ =>
        qPochhammerInfinity (-a * q) q /
          qPochhammerInfinity (-q) q * z)
      hparity
  rw [← leftSeries_eq_parityLeftSeries] at hmul
  have hpair :=
    qPochhammerInfinity_mul_neg (a * q) q hq
  have hsplit :=
    qPochhammerInfinity_even_odd (-q) q hq
  have hnegOdd :
      qPochhammerInfinity (-q) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q) (q ^ 2) (by first | exact hq | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [sourceDomain] using hq )
      (Heine.norm_sq_lt_one q hq)
  have hnegEven :
      qPochhammerInfinity (-q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q ^ 2) (q ^ 2)
      (by simpa using Heine.norm_sq_lt_one q hq)
      (Heine.norm_sq_lt_one q hq)
  rw [hsplit] at hmul ⊢
  have hnegq : -q * q = -q ^ 2 := by ring
  rw [hnegq] at hmul ⊢
  try dsimp only at hmul
  rw [hmul]
  have hp :
      qPochhammerInfinity (-a * q) q *
          qPochhammerInfinity (a * q) q =
        qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) := by
    rw [mul_comm]
    simpa [neg_mul, mul_pow] using hpair
  exact quotient_split_algebra
    (qPochhammerInfinity (-a * q) q)
    (qPochhammerInfinity (a * q) q)
    (qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2))
    (qPochhammerInfinity (-q) (q ^ 2))
    (qPochhammerInfinity (-q ^ 2) (q ^ 2))
    (parityEvenSeries (a * q) q)
    (parityOddSeries (a * q) q)
    hnegOdd hnegEven hp

/-! ## The even Heine branch: equation (1.4.3) -/

/-- Multiplying finite q-Pochhammers with opposite parameters squares both. -/
theorem finitePoch_mul_neg (c Q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch c Q n *
        RNotes.Upstream.finiteQPoch (-c) Q n =
      RNotes.Upstream.finiteQPoch (c ^ 2) (Q ^ 2) n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ, ← ih]
      ring

/-- The auxiliary even term after elementary finite-product simplification. -/
noncomputable def t1AuxTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (a ^ 2 * q ^ 2) ^ n /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 4) n)

/-- The auxiliary even series. -/
noncomputable def t1AuxSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, t1AuxTerm a q n

/-- The parity-even summand is the simplified auxiliary term. -/
theorem parityEvenTerm_eq_t1AuxTerm (a q : ℂ) (n : ℕ) :
    parityEvenTerm (a * q) q n = t1AuxTerm a q n := by
  have heven := Entry_1_4_2.finite_euler_even_odd q n
  have hsign := finitePoch_mul_neg q (q ^ 2) n
  have hqpow : q ^ (2 * n) = (q ^ 2) ^ n := by
    rw [← pow_mul]
  unfold parityEvenTerm t1AuxTerm
  rw [heven]
  have hden :
      (RNotes.Upstream.finiteQPoch q (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n) *
          RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n =
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 4) n := by
    rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, ← hsign]
    ring
  rw [hden]
  congr 1
  rw [mul_pow, hqpow, mul_pow]
  ring

/-- The parity-even series is the simplified auxiliary series. -/
theorem parityEvenSeries_eq_t1AuxSeries (a q : ℂ) :
    parityEvenSeries (a * q) q = t1AuxSeries a q := by
  apply tsum_congr
  exact parityEvenTerm_eq_t1AuxTerm a q

/-- The auxiliary parameter for the even Heine branch. -/
noncomputable def t1Parameter (a q : ℂ) (N : ℕ) : ℂ :=
  auxiliaryParameter (a * q) (q ^ 2) N

/-- Polynomial form of `(q²/τ;q⁴)_n τ^n`. -/
noncomputable def t1ScaledPoch (q τ : ℂ) (n : ℕ) : ℂ :=
  Entry_1_3_2.scaledFinitePoch τ (-q ^ 2) (q ^ 4) n

/-- Deformation of the first right series before `τ → 0`. -/
noncomputable def t1DeformedFirstTerm
    (a q τ : ℂ) (n : ℕ) : ℂ :=
  t1ScaledPoch q τ n *
      RNotes.Upstream.finiteQPoch
        (a ^ 2 * q ^ 2) (q ^ 2) (2 * n) /
    RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n

/-- Deformation of the first right series. -/
noncomputable def t1DeformedFirstSeries (a q τ : ℂ) : ℂ :=
  ∑' n : ℕ, t1DeformedFirstTerm a q τ n

/-- Deformation of the auxiliary even term before `τ → 0`. -/
noncomputable def t1DeformedAuxTerm
    (a q τ : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch τ (q ^ 4) n *
      (a ^ 2 * q ^ 2) ^ n /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 4) n)

/-- Deformation of the auxiliary even series. -/
noncomputable def t1DeformedAuxSeries (a q τ : ℂ) : ℂ :=
  ∑' n : ℕ, t1DeformedAuxTerm a q τ n

/-- The even-branch auxiliary parameters tend to zero. -/
theorem tendsto_t1Parameter_zero (a q : ℂ)
    (hq : sourceDomain q) :
    Tendsto (t1Parameter a q) atTop (𝓝 0) := by
  exact tendsto_auxiliaryParameter_zero
    (a * q) (q ^ 2) (Heine.norm_sq_lt_one q hq)

/-- The even-branch auxiliary parameters are nonzero. -/
theorem t1Parameter_ne_zero (a q : ℂ)
    (hq : sourceDomain q) (haq : ‖a * q‖ < 1)
    (hq0 : q ≠ 0) (N : ℕ) :
    t1Parameter a q N ≠ 0 := by
  exact auxiliaryParameter_ne_zero (a * q) (q ^ 2)
    (Heine.norm_sq_lt_one q hq) haq (pow_ne_zero 2 hq0) N

/-- The even-branch auxiliary parameters lie in the open unit disk. -/
theorem norm_t1Parameter_lt_one (a q : ℂ)
    (hq : sourceDomain q) (haq : ‖a * q‖ < 1) (N : ℕ) :
    ‖t1Parameter a q N‖ < 1 :=
  norm_auxiliaryParameter_lt_one (a * q) (q ^ 2)
    (Heine.norm_sq_lt_one q hq) haq N

/-- The singular finite product equals its polynomial form away from zero. -/
theorem t1_finitePoch_mul_pow_eq_scaled (q τ : ℂ)
    (hτ : τ ≠ 0) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (q ^ 2 / τ) (q ^ 4) n *
        τ ^ n =
      t1ScaledPoch q τ n := by
  have h :=
    Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
      τ (-q ^ 2) (q ^ 4) hτ n
  simpa [t1ScaledPoch] using h

/-- At zero the scaled product is `(-1)^n q^(2n²)`. -/
theorem t1ScaledPoch_zero (q : ℂ) (n : ℕ) :
    t1ScaledPoch q 0 n = (-1 : ℂ) ^ n * q ^ (2 * n ^ 2) := by
  induction n with
  | zero =>
      simp [t1ScaledPoch, Entry_1_3_2.scaledFinitePoch]
  | succ n ih =>
      rw [t1ScaledPoch,
        Entry_1_3_2.scaledFinitePoch_succ]
      rw [zero_add, ← t1ScaledPoch, ih]
      have hsquare :
          2 * (n + 1) ^ 2 = 2 * n ^ 2 + 4 * n + 2 := by
        ring
      rw [hsquare, pow_add, pow_add, pow_succ, ← pow_mul]
      ring

/-- The specialized Heine left term is the first-series deformation. -/
theorem t1_heineLeftTerm_eq (a q τ : ℂ)
    (hτ : τ ≠ 0) (n : ℕ) :
    Heine.leftTerm (q ^ 2 / τ) (a ^ 2 * q ^ 2) 0
        (q ^ 2) τ n =
      t1DeformedFirstTerm a q τ n := by
  unfold Heine.leftTerm t1DeformedFirstTerm
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring,
    Entry_1_3_2.finiteQPoch_zero_parameter]
  simp only [mul_one]
  have hscaled := t1_finitePoch_mul_pow_eq_scaled q τ hτ n
  calc
    RNotes.Upstream.finiteQPoch (q ^ 2 / τ) (q ^ 4) n *
          RNotes.Upstream.finiteQPoch
            (a ^ 2 * q ^ 2) (q ^ 2) (2 * n) /
          RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n *
          τ ^ n =
        (RNotes.Upstream.finiteQPoch (q ^ 2 / τ) (q ^ 4) n *
            τ ^ n) *
          RNotes.Upstream.finiteQPoch
            (a ^ 2 * q ^ 2) (q ^ 2) (2 * n) /
          RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n := by
      ring
    _ = t1DeformedFirstTerm a q τ n := by
      rw [hscaled]
      rfl

/-- The specialized Heine right term is the auxiliary-series deformation. -/
theorem t1_heineRightTerm_eq (a q τ : ℂ)
    (hτ : τ ≠ 0) (n : ℕ) :
    Heine.rightTerm (q ^ 2 / τ) (a ^ 2 * q ^ 2) 0
        (q ^ 2) τ n =
      t1DeformedAuxTerm a q τ n := by
  have hproduct : (q ^ 2 / τ) * τ = q ^ 2 := by
    field_simp [hτ]
  unfold Heine.rightTerm t1DeformedAuxTerm
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, hproduct]
  simp [Entry_1_3_2.finiteQPoch_zero_parameter]
  ring

/-- Equality of the specialized Heine left and deformed series. -/
theorem t1_heineLeftSeries_eq (a q τ : ℂ) (hτ : τ ≠ 0) :
    Heine.leftSeries (q ^ 2 / τ) (a ^ 2 * q ^ 2) 0
        (q ^ 2) τ =
      t1DeformedFirstSeries a q τ := by
  apply tsum_congr
  exact t1_heineLeftTerm_eq a q τ hτ

/-- Equality of the specialized Heine right and deformed series. -/
theorem t1_heineRightSeries_eq (a q τ : ℂ) (hτ : τ ≠ 0) :
    Heine.rightSeries (q ^ 2 / τ) (a ^ 2 * q ^ 2) 0
        (q ^ 2) τ =
      t1DeformedAuxSeries a q τ := by
  apply tsum_congr
  exact t1_heineRightTerm_eq a q τ hτ

/-- Fixed coefficient of the first-series deformation. -/
noncomputable def t1FirstCoefficient (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch
      (a ^ 2 * q ^ 2) (q ^ 2) (2 * n) *
    (RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n)⁻¹

/-- Fixed coefficient of the auxiliary-series deformation. -/
noncomputable def t1AuxCoefficient (a q : ℂ) (n : ℕ) : ℂ :=
  (a ^ 2 * q ^ 2) ^ n *
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 4) n)⁻¹

/-- The first deformation separates into varying and fixed factors. -/
theorem t1DeformedFirstTerm_eq (a q τ : ℂ) (n : ℕ) :
    t1DeformedFirstTerm a q τ n =
      t1ScaledPoch q τ n * t1FirstCoefficient a q n := by
  unfold t1DeformedFirstTerm t1FirstCoefficient
  rw [div_eq_mul_inv]
  ring

/-- The auxiliary deformation separates into varying and fixed factors. -/
theorem t1DeformedAuxTerm_eq (a q τ : ℂ) (n : ℕ) :
    t1DeformedAuxTerm a q τ n =
      RNotes.Upstream.finiteQPoch τ (q ^ 4) n *
        t1AuxCoefficient a q n := by
  unfold t1DeformedAuxTerm t1AuxCoefficient
  rw [div_eq_mul_inv]
  ring

/-- The first target term uses the fixed deformation coefficient. -/
theorem firstRightTerm_eq_t1 (a q : ℂ) (n : ℕ) :
    firstRightTerm a q n =
      ((-1 : ℂ) ^ n * q ^ (2 * n ^ 2)) *
        t1FirstCoefficient a q n := by
  unfold firstRightTerm t1FirstCoefficient
  rw [div_eq_mul_inv]
  ring

/-- The auxiliary target term uses the fixed deformation coefficient. -/
theorem t1AuxTerm_eq_coefficient (a q : ℂ) (n : ℕ) :
    t1AuxTerm a q n = t1AuxCoefficient a q n := by
  unfold t1AuxTerm t1AuxCoefficient
  rw [div_eq_mul_inv]

/-- Pointwise convergence of the first-series deformation. -/
theorem tendsto_t1DeformedFirstTerm (a q : ℂ)
    (hq : sourceDomain q) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        t1DeformedFirstTerm a q (t1Parameter a q N) n)
      atTop (𝓝 (firstRightTerm a q n)) := by
  rw [firstRightTerm_eq_t1]
  have hscaled :
      Tendsto
        (fun N : ℕ => t1ScaledPoch q (t1Parameter a q N) n)
        atTop (𝓝 (t1ScaledPoch q 0 n)) := by
    unfold t1ScaledPoch Entry_1_3_2.scaledFinitePoch
    apply tendsto_finset_prod (Finset.range n)
    intro k _hk
    convert
      (tendsto_t1Parameter_zero a q hq).add_const
        (-q ^ 2 * (q ^ 4) ^ k) using 1 <;> (try rfl)
  rw [t1ScaledPoch_zero] at hscaled
  simpa [t1DeformedFirstTerm_eq] using
    hscaled.mul_const (t1FirstCoefficient a q n)

/-- Pointwise convergence of the auxiliary-series deformation. -/
theorem tendsto_t1DeformedAuxTerm (a q : ℂ)
    (hq : sourceDomain q) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        t1DeformedAuxTerm a q (t1Parameter a q N) n)
      atTop (𝓝 (t1AuxTerm a q n)) := by
  rw [t1AuxTerm_eq_coefficient]
  have ht :=
    tendsto_finite_auxiliaryPoch
      (a * q) (q ^ 2) 1 (Heine.norm_sq_lt_one q hq) n
  simpa [t1Parameter, t1DeformedAuxTerm_eq, mul_one,
    show (q ^ 2) ^ 2 = q ^ 4 by ring] using
    ht.mul_const (t1AuxCoefficient a q n)

/-- The first fixed coefficients are uniformly bounded. -/
theorem exists_t1FirstCoefficient_norm_bound (a q : ℂ)
    (hq : sourceDomain q) :
    ∃ C : ℝ, ∀ n : ℕ, ‖t1FirstCoefficient a q n‖ ≤ C := by
  have hq2 := Heine.norm_sq_lt_one q hq
  have hq4 := norm_q_four_lt_one q hq
  obtain ⟨C₁, hC₁⟩ :=
    Entry_1_4_3.exists_finiteQPoch_norm_bound
      (a ^ 2 * q ^ 2) (q ^ 2) hq2
  obtain ⟨C₂, hC₂⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 4) (q ^ 4) hq4
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 4) (q ^ 4) hq4 hq4)
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch
        (a ^ 2 * q ^ 2) (q ^ 2) 0)).trans (hC₁ 0)
  refine ⟨C₁ * C₂, ?_⟩
  intro n
  rw [t1FirstCoefficient, norm_mul]
  exact mul_le_mul (hC₁ (2 * n)) (hC₂ n) (norm_nonneg _) hC₁0

/-- The auxiliary fixed denominator coefficient is uniformly bounded. -/
theorem exists_t1DenominatorCoefficient_norm_bound (q : ℂ)
    (hq : sourceDomain q) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 4) n)⁻¹‖ ≤ C := by
  have hq2 := Heine.norm_sq_lt_one q hq
  have hq4 := norm_q_four_lt_one q hq
  obtain ⟨C₁, hC₁⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 2) (q ^ 2) hq2 hq2)
  obtain ⟨C₂, hC₂⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 4) hq4
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 2) (q ^ 4) hq2 hq4)
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)⁻¹).trans
      (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 4) 0)⁻¹).trans
      (hC₂ 0)
  refine ⟨C₁ * C₂, ?_⟩
  intro n
  rw [mul_inv_rev, norm_mul]
  calc
    _ ≤ C₂ * C₁ :=
      mul_le_mul (hC₂ n) (hC₁ n) (norm_nonneg _) hC₂0
    _ = C₁ * C₂ := by ring

/-- Uniform bound for the scaled singular product in the even branch. -/
theorem norm_t1ScaledPoch_le (a q : ℂ)
    (hq : sourceDomain q) (haq : ‖a * q‖ < 1)
    (N n : ℕ) :
    ‖t1ScaledPoch q (t1Parameter a q N) n‖ ≤
      (auxiliaryRadius (a * q) (q ^ 2) + ‖q ^ 2‖) ^ n := by
  have hbound :=
    Entry_1_3_2.norm_scaledFinitePoch_le_general
      (t1Parameter a q N) (-q ^ 2) (q ^ 4)
      (norm_q_four_lt_one q hq) n
  change
    ‖Entry_1_3_2.scaledFinitePoch
        (t1Parameter a q N) (-q ^ 2) (q ^ 4) n‖ ≤
      (auxiliaryRadius (a * q) (q ^ 2) + ‖q ^ 2‖) ^ n
  have hparameter :=
    norm_auxiliaryParameter_le (a * q) (q ^ 2)
      (Heine.norm_sq_lt_one q hq) haq N
  simpa [norm_neg] using hbound.trans
    (pow_le_pow_left₀ (by positivity)
      (add_le_add hparameter le_rfl) n)

/-- Dominated convergence for the first-series deformation. -/
theorem tendsto_t1DeformedFirstSeries (a q : ℂ)
    (hq : sourceDomain q) (haq : ‖a * q‖ < 1) :
    Tendsto
      (fun N : ℕ =>
        t1DeformedFirstSeries a q (t1Parameter a q N))
      atTop (𝓝 (firstRightSeries a q)) := by
  obtain ⟨C, hC⟩ := exists_t1FirstCoefficient_norm_bound a q hq
  let r : ℝ := auxiliaryRadius (a * q) (q ^ 2) + ‖q ^ 2‖
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact add_nonneg
      (auxiliaryRadius_pos (a * q) (q ^ 2)
        (Heine.norm_sq_lt_one q hq) haq).le
      (norm_nonneg (q ^ 2))
  have hr1 : r < 1 :=
    auxiliaryRadius_add_norm_q_lt_one (a * q) (q ^ 2)
      (Heine.norm_sq_lt_one q hq) haq
  have hbound : Summable (fun n : ℕ => C * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖t1DeformedFirstTerm a q (t1Parameter a q N) n‖ ≤
          C * r ^ n := by
    apply Eventually.of_forall
    intro N n
    rw [t1DeformedFirstTerm_eq, norm_mul]
    calc
      _ ≤ r ^ n * C :=
        mul_le_mul (norm_t1ScaledPoch_le a q hq haq N n)
          (hC n) (norm_nonneg _) (pow_nonneg hr0 n)
      _ = C * r ^ n := by ring
  have ht :=
    tendsto_tsum_of_dominated_convergence hbound
      (tendsto_t1DeformedFirstTerm a q hq) hdominated
  simpa [t1DeformedFirstSeries, firstRightSeries] using ht

/-- Dominated convergence for the auxiliary even-series deformation. -/
theorem tendsto_t1DeformedAuxSeries (a q : ℂ)
    (hq : sourceDomain q) (haq : ‖a * q‖ < 1) :
    Tendsto
      (fun N : ℕ =>
        t1DeformedAuxSeries a q (t1Parameter a q N))
      atTop (𝓝 (t1AuxSeries a q)) := by
  obtain ⟨C, hC⟩ := exists_t1DenominatorCoefficient_norm_bound q hq
  let r : ℝ :=
    (1 + auxiliaryRadius (a * q) (q ^ 2)) * ‖a * q‖ ^ 2
  have hradius : 0 < auxiliaryRadius (a * q) (q ^ 2) :=
    auxiliaryRadius_pos (a * q) (q ^ 2)
      (Heine.norm_sq_lt_one q hq) haq
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact mul_nonneg
      (by linarith)
      (sq_nonneg ‖a * q‖)
  have hr1 : r < 1 :=
    one_add_auxiliaryRadius_mul_norm_b_sq_lt_one
      (a * q) (q ^ 2) (Heine.norm_sq_lt_one q hq) haq
  have hbound : Summable (fun n : ℕ => C * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖t1DeformedAuxTerm a q (t1Parameter a q N) n‖ ≤
          C * r ^ n := by
    apply Eventually.of_forall
    intro N n
    rw [t1DeformedAuxTerm_eq, t1AuxCoefficient, norm_mul,
      norm_mul, norm_pow]
    have hfinite :
        ‖RNotes.Upstream.finiteQPoch
            (t1Parameter a q N) (q ^ 4) n‖ ≤
          (1 + auxiliaryRadius (a * q) (q ^ 2)) ^ n := by
      simpa [t1Parameter, mul_one,
        show (q ^ 2) ^ 2 = q ^ 4 by ring] using
        norm_finite_auxiliaryPoch_le
          (a * q) (q ^ 2) 1 (Heine.norm_sq_lt_one q hq)
          haq (by simp) N n
    have hpower :
        ‖a ^ 2 * q ^ 2‖ ^ n = ‖a * q‖ ^ (2 * n) := by
      rw [show a ^ 2 * q ^ 2 = (a * q) ^ 2 by ring,
        norm_pow, ← pow_mul]
    rw [hpower]
    calc
      _ = ‖RNotes.Upstream.finiteQPoch
              (t1Parameter a q N) (q ^ 4) n‖ *
            (‖a * q‖ ^ (2 * n) *
              ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
                RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 4) n)⁻¹‖) := by
        ring
      _ ≤ (1 + auxiliaryRadius (a * q) (q ^ 2)) ^ n *
            (‖a * q‖ ^ (2 * n) * C) :=
        mul_le_mul hfinite
          (mul_le_mul_of_nonneg_left (hC n)
            (pow_nonneg (norm_nonneg (a * q)) (2 * n)))
          (mul_nonneg (pow_nonneg (norm_nonneg (a * q)) (2 * n))
            (norm_nonneg _))
          (pow_nonneg (by linarith) n)
      _ = C * r ^ n := by
        dsimp [r]
        rw [mul_pow, ← pow_mul]
        ring
  have ht :=
    tendsto_tsum_of_dominated_convergence hbound
      (tendsto_t1DeformedAuxTerm a q hq) hdominated
  simpa [t1DeformedAuxSeries, t1AuxSeries] using ht

/-- The denominator parameters in the even Heine branch are admissible. -/
theorem t1_denominators (q : ℂ) (hq : sourceDomain q) :
    Heine.DenominatorAdmissible (q ^ 2) (q ^ 4) := by
  exact denominatorAdmissible_of_norm_lt_one (q ^ 2) (q ^ 4)
    (Heine.norm_sq_lt_one q hq)
    (norm_q_four_lt_one q hq)

/-- The finite-parameter Heine identity for the even branch. -/
theorem t1_deformed_identity (a q : ℂ)
    (hq : sourceDomain q) (haq : ‖a * q‖ < 1)
    (ha0 : a ≠ 0) (hq0 : q ≠ 0) (N : ℕ) :
    qPochhammerInfinity (t1Parameter a q N) (q ^ 4) *
        t1DeformedFirstSeries a q (t1Parameter a q N) =
      qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) *
        qPochhammerInfinity (q ^ 2) (q ^ 4) *
        t1DeformedAuxSeries a q (t1Parameter a q N) := by
  let τ := t1Parameter a q N
  have hτ : τ ≠ 0 := t1Parameter_ne_zero a q hq haq hq0 N
  have ht := norm_t1Parameter_lt_one a q hq haq N
  have hB : ‖a ^ 2 * q ^ 2‖ < 1 := by
    rw [show a ^ 2 * q ^ 2 = (a * q) ^ 2 by ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg (a * q)) haq (by norm_num)
  have hB0 : a ^ 2 * q ^ 2 ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero 2 ha0) (pow_ne_zero 2 hq0)
  have hproduct : (q ^ 2 / τ) * τ = q ^ 2 := by
    field_simp [hτ]
  have hat :
      Heine.DenominatorAdmissible
        ((q ^ 2 / τ) * τ) ((q ^ 2) ^ 2) := by
    rw [hproduct, show (q ^ 2) ^ 2 = q ^ 4 by ring]
    exact t1_denominators q hq
  have htrans :=
    Heine.transformation_crossMultiplied
      (q ^ 2 / τ) (a ^ 2 * q ^ 2) 0 (q ^ 2) τ
      (Heine.norm_sq_lt_one q hq) hB hB0 ht
      (zero_denominatorAdmissible (q ^ 2))
      hat
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, hproduct,
    t1_heineLeftSeries_eq a q τ hτ,
    t1_heineRightSeries_eq a q τ hτ] at htrans
  simpa [τ, qPochhammerInfinity, qPochhammerFactor] using htrans

/-- The varying product in the even branch tends to one. -/
theorem tendsto_t1Product_one (a q : ℂ)
    (hq : sourceDomain q) :
    Tendsto
      (fun N : ℕ =>
        qPochhammerInfinity (t1Parameter a q N) (q ^ 4))
      atTop (𝓝 1) := by
  change Tendsto
    (fun N : ℕ =>
      qPochhammerInfinity
        (auxiliaryScale (a * q) (q ^ 2) * ((q ^ 2) ^ 2) ^ N)
        (q ^ 4)) atTop (𝓝 1)
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring]
  exact tendsto_qPochhammerInfinity_parameter_qpow
    (auxiliaryScale (a * q) (q ^ 2)) (q ^ 4)
    (norm_q_four_lt_one q hq)

/--
Taking the even-branch Heine limit yields equation (1.4.3) before the
elementary reciprocal-product simplification.
-/
theorem t1_limit_identity (a q : ℂ)
    (hq : sourceDomain q) (haq : ‖a * q‖ < 1)
    (ha0 : a ≠ 0) (hq0 : q ≠ 0) :
    firstRightSeries a q =
      qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) *
        qPochhammerInfinity (q ^ 2) (q ^ 4) *
        t1AuxSeries a q := by
  have hequality (N : ℕ) :=
    t1_deformed_identity a q hq haq ha0 hq0 N
  have hleft :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity (t1Parameter a q N) (q ^ 4) *
            t1DeformedFirstSeries a q (t1Parameter a q N))
        atTop (𝓝 (firstRightSeries a q)) := by
    have ht := (tendsto_t1Product_one a q hq).mul
      (tendsto_t1DeformedFirstSeries a q hq haq)
    simpa using ht
  have hright :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) *
            qPochhammerInfinity (q ^ 2) (q ^ 4) *
            t1DeformedAuxSeries a q (t1Parameter a q N))
        atTop
        (𝓝
          (qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) *
            qPochhammerInfinity (q ^ 2) (q ^ 4) *
            t1AuxSeries a q)) :=
    (tendsto_const_nhds.mul tendsto_const_nhds).mul
      (tendsto_t1DeformedAuxSeries a q hq haq)
  exact tendsto_nhds_unique
    (hleft.congr' (Eventually.of_forall hequality)) hright

/-- The product `(q²;q⁴)_∞` is the reciprocal of `(-q²;q²)_∞`. -/
theorem t1_reciprocal_product (q : ℂ) (hq : sourceDomain q) :
    qPochhammerInfinity (-q ^ 2) (q ^ 2) *
        qPochhammerInfinity (q ^ 2) (q ^ 4) = 1 := by
  have hq2 := Heine.norm_sq_lt_one q hq
  have hmul :=
    qPochhammerInfinity_mul_neg (q ^ 2) (q ^ 2) hq2
  have hsplit :=
    qPochhammerInfinity_even_odd (q ^ 2) (q ^ 2) hq2
  have hsplit' :
      qPochhammerInfinity (q ^ 2) (q ^ 2) =
        qPochhammerInfinity (q ^ 2) (q ^ 4) *
          qPochhammerInfinity (q ^ 4) (q ^ 4) := by
    simpa [show q ^ 2 * q ^ 2 = q ^ 4 by ring,
      show (q ^ 2) ^ 2 = q ^ 4 by ring] using hsplit
  have hnonzero :
      qPochhammerInfinity (q ^ 4) (q ^ 4) ≠ 0 := by
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q ^ 4) (q ^ 4) (norm_q_four_lt_one q hq)
      (norm_q_four_lt_one q hq)
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hmul
  apply mul_right_cancel₀ hnonzero
  calc
    (qPochhammerInfinity (-q ^ 2) (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 4)) *
          qPochhammerInfinity (q ^ 4) (q ^ 4) =
        (qPochhammerInfinity (q ^ 2) (q ^ 4) *
          qPochhammerInfinity (q ^ 4) (q ^ 4)) *
          qPochhammerInfinity (-q ^ 2) (q ^ 2) := by ring
    _ = qPochhammerInfinity (q ^ 2) (q ^ 2) *
          qPochhammerInfinity (-q ^ 2) (q ^ 2) := by rw [← hsplit']
    _ = qPochhammerInfinity (q ^ 4) (q ^ 4) := hmul
    _ = 1 * qPochhammerInfinity (q ^ 4) (q ^ 4) := by ring

/-- Equation (1.4.3), identifying the even branch with the first source sum. -/
theorem localEvenBranch (a q : ℂ)
    (hq : sourceDomain q) (haq : ‖a * q‖ < 1)
    (ha0 : a ≠ 0) (hq0 : q ≠ 0) :
    qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) /
          qPochhammerInfinity (-q ^ 2) (q ^ 2) *
        parityEvenSeries (a * q) q =
      firstRightSeries a q := by
  rw [parityEvenSeries_eq_t1AuxSeries]
  have hlimit := t1_limit_identity a q hq haq ha0 hq0
  have hneg :
      qPochhammerInfinity (-q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q ^ 2) (q ^ 2)
      (by simpa using Heine.norm_sq_lt_one q hq)
      (Heine.norm_sq_lt_one q hq)
  have hinv :
      (qPochhammerInfinity (-q ^ 2) (q ^ 2))⁻¹ =
        qPochhammerInfinity (q ^ 2) (q ^ 4) := by
    apply mul_left_cancel₀ hneg
    rw [mul_inv_cancel₀ hneg, t1_reciprocal_product q hq]
  rw [div_eq_mul_inv, hinv]
  exact hlimit.symm

/-! ## The odd Heine branch: equation (1.4.4) -/

/-- A finite q-Pochhammer splits into its even and odd indexed factors. -/
theorem finitePoch_even_odd (c Q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch c Q (2 * n) =
      RNotes.Upstream.finiteQPoch c (Q ^ 2) n *
        RNotes.Upstream.finiteQPoch (c * Q) (Q ^ 2) n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ, ih,
        RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ]
      have heven : Q ^ (2 * n) = (Q ^ 2) ^ n := by
        rw [← pow_mul]
      have hodd : Q ^ (2 * n + 1) = Q * (Q ^ 2) ^ n := by
        rw [pow_add, heven]
        ring
      rw [heven, hodd]
      ring

/-- The auxiliary odd summand after the finite products are split. -/
noncomputable def t2AuxTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (a ^ 2 * q ^ 2) ^ n /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (-q ^ 2) (-q) (2 * n))

/-- The auxiliary odd series to which Heine's transformation is applied. -/
noncomputable def t2AuxSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, t2AuxTerm a q n

/-- The first `2n+1` Euler factors split at the initial factor. -/
theorem finiteEuler_odd_split (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch q q (2 * n + 1) =
      (1 - q) *
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
        RNotes.Upstream.finiteQPoch (q ^ 3) (q ^ 2) n := by
  have h := finiteQPoch_add q q 1 (2 * n)
  rw [show 1 + 2 * n = 2 * n + 1 by omega, pow_one,
    show q * q = q ^ 2 by ring,
    finitePoch_even_odd (q ^ 2) q n] at h
  simpa [RNotes.Upstream.finiteQPoch_succ,
    show q ^ 2 * q = q ^ 3 by ring, mul_assoc] using h

/-- Splitting the alternating product produces the other two odd factors. -/
theorem finiteAlternating_odd_split (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (-q ^ 2) (-q) (2 * n) =
      RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n *
        RNotes.Upstream.finiteQPoch (q ^ 3) (q ^ 2) n := by
  first | exact finitePoch_even_odd (-q ^ 2) (-q) n
        | (have hsimpa_aux := finitePoch_even_odd (-q ^ 2) (-q) n; simp [show (-q) ^ 2 = q ^ 2 by ring, show (-q ^ 2) * (-q) = q ^ 3 by ring] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := finitePoch_even_odd (-q ^ 2) (-q) n; simp [show (-q) ^ 2 = q ^ 2 by ring, show (-q ^ 2) * (-q) = q ^ 3 by ring] at hsimpa_aux ⊢; exact hsimpa_aux)
        | simpa [show (-q) ^ 2 = q ^ 2 by ring, show (-q ^ 2) * (-q) = q ^ 3 by ring] using finitePoch_even_odd (-q ^ 2) (-q) n

/-- The parity-odd term is a scalar multiple of the Heine auxiliary term. -/
theorem parityOddTerm_eq_t2AuxTerm (a q : ℂ)
    (hq1 : 1 - q ≠ 0) (n : ℕ) :
    parityOddTerm (a * q) q n =
      (a * q / (1 - q)) * t2AuxTerm a q n := by
  have hEuler := finiteEuler_odd_split q n
  have hAlt := finiteAlternating_odd_split q n
  unfold parityOddTerm t2AuxTerm
  rw [hEuler, hAlt]
  field_simp [hq1]
  rw [mul_pow]
  ring

/-- The parity-odd series is the corresponding scalar multiple. -/
theorem parityOddSeries_eq_t2AuxSeries (a q : ℂ)
    (hq1 : 1 - q ≠ 0) :
    parityOddSeries (a * q) q =
      (a * q / (1 - q)) * t2AuxSeries a q := by
  rw [parityOddSeries, t2AuxSeries, ← tsum_mul_left]
  apply tsum_congr
  exact parityOddTerm_eq_t2AuxTerm a q hq1

/-- A nonzero parameter sequence tending to zero for the odd Heine branch. -/
noncomputable def t2Parameter (a q : ℂ) (N : ℕ) : ℂ :=
  auxiliaryScale (a * q) q * (-q) ^ N

/-- Polynomial form of `(-q²/β;-q)_n β^n`. -/
noncomputable def t2ScaledPoch (q β : ℂ) (n : ℕ) : ℂ :=
  Entry_1_3_2.scaledFinitePoch β (q ^ 2) (-q) n

/-- Deformation of the odd auxiliary summand before `β → 0`. -/
noncomputable def t2DeformedAuxTerm
    (a q β : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch β (-q) (2 * n) *
      (a ^ 2 * q ^ 2) ^ n /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (-q ^ 2) (-q) (2 * n))

/-- Deformation of the odd auxiliary series. -/
noncomputable def t2DeformedAuxSeries (a q β : ℂ) : ℂ :=
  ∑' n : ℕ, t2DeformedAuxTerm a q β n

/-- The transformed summand before taking `β → 0`. -/
noncomputable def t2DeformedRightTerm
    (a q β : ℂ) (n : ℕ) : ℂ :=
  t2ScaledPoch q β n *
      RNotes.Upstream.finiteQPoch
        (a ^ 2 * q ^ 2) (q ^ 2) n /
    RNotes.Upstream.finiteQPoch (-q) (-q) n

/-- The transformed series before taking `β → 0`. -/
noncomputable def t2DeformedRightSeries (a q β : ℂ) : ℂ :=
  ∑' n : ℕ, t2DeformedRightTerm a q β n

/-- The limiting transformed summand. -/
noncomputable def t2RightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch
      (a ^ 2 * q ^ 2) (q ^ 2) n *
      (-q) ^ (RNotesQseries.triangular n + n) /
    RNotes.Upstream.finiteQPoch (-q) (-q) n

/-- The limiting transformed series. -/
noncomputable def t2RightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, t2RightTerm a q n

/-- The odd-branch parameters tend to zero. -/
theorem tendsto_t2Parameter_zero (a q : ℂ)
    (hq : sourceDomain q) :
    Tendsto (t2Parameter a q) atTop (𝓝 0) := by
  have hpow : Tendsto (fun N : ℕ => (-q) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by first | exact hq | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [sourceDomain] using hq )
  first | exact tendsto_const_nhds.mul hpow | (have hsimpa_aux := tendsto_const_nhds.mul hpow; simp [t2Parameter] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := tendsto_const_nhds.mul hpow; simp [t2Parameter] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta t2Parameter; simpa [t2Parameter] using tendsto_const_nhds.mul hpow) | simpa [t2Parameter] using tendsto_const_nhds.mul hpow

/-- Every odd-branch parameter has norm at most the auxiliary radius. -/
theorem norm_t2Parameter_le (a q : ℂ)
    (hq : sourceDomain q) (haq : ‖a * q‖ < 1) (N : ℕ) :
    ‖t2Parameter a q N‖ ≤ auxiliaryRadius (a * q) q := by
  rw [t2Parameter, norm_mul, norm_pow, norm_neg,
    norm_auxiliaryScale (a * q) q hq haq]
  have hpow : ‖q‖ ^ N ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  simpa using mul_le_mul_of_nonneg_left hpow
    (auxiliaryRadius_pos (a * q) q hq haq).le

/-- Every odd-branch parameter lies in the open unit disk. -/
theorem norm_t2Parameter_lt_one (a q : ℂ)
    (hq : sourceDomain q) (haq : ‖a * q‖ < 1) (N : ℕ) :
    ‖t2Parameter a q N‖ < 1 :=
  (norm_t2Parameter_le a q hq haq N).trans_lt
    (auxiliaryRadius_lt_one (a * q) q hq haq)

/-- The odd-branch parameters are nonzero away from `q=0`. -/
theorem t2Parameter_ne_zero (a q : ℂ)
    (hq : sourceDomain q) (haq : ‖a * q‖ < 1)
    (hq0 : q ≠ 0) (N : ℕ) :
    t2Parameter a q N ≠ 0 := by
  apply mul_ne_zero
  · rw [auxiliaryScale]
    exact_mod_cast ne_of_gt (auxiliaryRadius_pos (a * q) q hq haq)
  · exact pow_ne_zero N (neg_ne_zero.mpr hq0)

/-- The singular finite product equals its polynomial form away from zero. -/
theorem t2_finitePoch_mul_pow_eq_scaled (q β : ℂ)
    (hβ : β ≠ 0) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (-q ^ 2 / β) (-q) n * β ^ n =
      t2ScaledPoch q β n := by
  simpa [t2ScaledPoch] using
    Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
      β (q ^ 2) (-q) hβ n

/-- At zero the scaled product has exponent `n(n+3)/2`. -/
theorem t2ScaledPoch_zero (q : ℂ) (n : ℕ) :
    t2ScaledPoch q 0 n =
      (-q) ^ (RNotesQseries.triangular n + n) := by
  induction n with
  | zero =>
      simp [t2ScaledPoch, Entry_1_3_2.scaledFinitePoch]
  | succ n ih =>
      rw [t2ScaledPoch,
        Entry_1_3_2.scaledFinitePoch_succ]
      rw [zero_add, ← t2ScaledPoch, ih,
        RNotesQseries.triangular_succ]
      rw [show RNotesQseries.triangular n + (n + 1) + (n + 1) =
          (RNotesQseries.triangular n + n) + (n + 2) by omega,
        pow_add, pow_add, pow_add, pow_two]
      ring

/-- The specialized Heine left term is the auxiliary deformation. -/
theorem t2_heineLeftTerm_eq (a q β : ℂ) (n : ℕ) :
    Heine.leftTerm 0 β (-q ^ 2) (-q)
        (a ^ 2 * q ^ 2) n =
      t2DeformedAuxTerm a q β n := by
  unfold Heine.leftTerm t2DeformedAuxTerm
  rw [Entry_1_3_2.finiteQPoch_zero_parameter]
  simp only [one_mul]
  rw [show (-q) ^ 2 = q ^ 2 by ring]
  ring

/-- The specialized Heine right term is the transformed deformation. -/
theorem t2_heineRightTerm_eq (a q β : ℂ)
    (hβ : β ≠ 0) (n : ℕ) :
    Heine.rightTerm 0 β (-q ^ 2) (-q)
        (a ^ 2 * q ^ 2) n =
      t2DeformedRightTerm a q β n := by
  unfold Heine.rightTerm t2DeformedRightTerm
  rw [zero_mul, Entry_1_3_2.finiteQPoch_zero_parameter]
  simp only [mul_one]
  have hscaled := t2_finitePoch_mul_pow_eq_scaled q β hβ n
  calc
    RNotes.Upstream.finiteQPoch (-q ^ 2 / β) (-q) n *
          RNotes.Upstream.finiteQPoch
            (a ^ 2 * q ^ 2) ((-q) ^ 2) n /
          RNotes.Upstream.finiteQPoch (-q) (-q) n * β ^ n =
        (RNotes.Upstream.finiteQPoch (-q ^ 2 / β) (-q) n *
            β ^ n) *
          RNotes.Upstream.finiteQPoch
            (a ^ 2 * q ^ 2) (q ^ 2) n /
          RNotes.Upstream.finiteQPoch (-q) (-q) n := by
      rw [show (-q) ^ 2 = q ^ 2 by ring]
      ring
    _ = t2DeformedRightTerm a q β n := by
      rw [hscaled]
      rfl

/-- Identification of the specialized Heine left series. -/
theorem t2_heineLeftSeries_eq (a q β : ℂ) :
    Heine.leftSeries 0 β (-q ^ 2) (-q)
        (a ^ 2 * q ^ 2) =
      t2DeformedAuxSeries a q β := by
  apply tsum_congr
  exact t2_heineLeftTerm_eq a q β

/-- Identification of the specialized Heine right series. -/
theorem t2_heineRightSeries_eq (a q β : ℂ) (hβ : β ≠ 0) :
    Heine.rightSeries 0 β (-q ^ 2) (-q)
        (a ^ 2 * q ^ 2) =
      t2DeformedRightSeries a q β := by
  apply tsum_congr
  exact t2_heineRightTerm_eq a q β hβ

/-- A finite q-Pochhammer tends to one with the odd auxiliary parameter. -/
theorem tendsto_t2FinitePoch_one (a q : ℂ)
    (hq : sourceDomain q) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        RNotes.Upstream.finiteQPoch
          (t2Parameter a q N) (-q) n)
      atTop (𝓝 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show (1 : ℂ) = 1 * 1 by ring]
      apply ih.mul
      have ht := (tendsto_t2Parameter_zero a q hq).mul_const ((-q) ^ n)
      simpa using tendsto_const_nhds.sub ht

/-- Pointwise convergence of the odd auxiliary deformation. -/
theorem tendsto_t2DeformedAuxTerm (a q : ℂ)
    (hq : sourceDomain q) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        t2DeformedAuxTerm a q (t2Parameter a q N) n)
      atTop (𝓝 (t2AuxTerm a q n)) := by
  have ht := tendsto_t2FinitePoch_one a q hq (2 * n)
  change Tendsto
    (fun N : ℕ =>
      RNotes.Upstream.finiteQPoch (t2Parameter a q N) (-q) (2 * n) *
          (a ^ 2 * q ^ 2) ^ n /
        (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (-q ^ 2) (-q) (2 * n)))
    atTop
    (𝓝
      ((a ^ 2 * q ^ 2) ^ n /
        (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (-q ^ 2) (-q) (2 * n))))
  simpa only [one_mul] using
    (ht.mul_const ((a ^ 2 * q ^ 2) ^ n)).div_const
      (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
        RNotes.Upstream.finiteQPoch (-q ^ 2) (-q) (2 * n))

/-- Pointwise convergence of the scaled transformed product. -/
theorem tendsto_t2ScaledPoch (a q : ℂ)
    (hq : sourceDomain q) (n : ℕ) :
    Tendsto
      (fun N : ℕ => t2ScaledPoch q (t2Parameter a q N) n)
      atTop (𝓝 (t2ScaledPoch q 0 n)) := by
  unfold t2ScaledPoch Entry_1_3_2.scaledFinitePoch
  apply tendsto_finset_prod (Finset.range n)
  intro k _hk
  exact (tendsto_t2Parameter_zero a q hq).add_const
    (q ^ 2 * (-q) ^ k)

/-- Pointwise convergence of the transformed odd deformation. -/
theorem tendsto_t2DeformedRightTerm (a q : ℂ)
    (hq : sourceDomain q) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        t2DeformedRightTerm a q (t2Parameter a q N) n)
      atTop (𝓝 (t2RightTerm a q n)) := by
  rw [t2RightTerm, ← t2ScaledPoch_zero q n]
  simpa [t2DeformedRightTerm, mul_comm] using
    ((tendsto_t2ScaledPoch a q hq n).mul_const
      (RNotes.Upstream.finiteQPoch
        (a ^ 2 * q ^ 2) (q ^ 2) n)).div_const
      (RNotes.Upstream.finiteQPoch (-q) (-q) n)

/-- The fixed inverse-denominator coefficient in the odd auxiliary term. -/
noncomputable def t2AuxDenominatorCoefficient (q : ℂ) (n : ℕ) : ℂ :=
  (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
    RNotes.Upstream.finiteQPoch (-q ^ 2) (-q) (2 * n))⁻¹

/-- The fixed coefficient in the transformed odd term. -/
noncomputable def t2RightCoefficient (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (a ^ 2 * q ^ 2) (q ^ 2) n *
    (RNotes.Upstream.finiteQPoch (-q) (-q) n)⁻¹

/-- The auxiliary deformation separates into varying and fixed factors. -/
theorem t2DeformedAuxTerm_eq (a q β : ℂ) (n : ℕ) :
    t2DeformedAuxTerm a q β n =
      RNotes.Upstream.finiteQPoch β (-q) (2 * n) *
        (a ^ 2 * q ^ 2) ^ n *
        t2AuxDenominatorCoefficient q n := by
  unfold t2DeformedAuxTerm t2AuxDenominatorCoefficient
  rw [div_eq_mul_inv]

/-- The transformed deformation separates into varying and fixed factors. -/
theorem t2DeformedRightTerm_eq (a q β : ℂ) (n : ℕ) :
    t2DeformedRightTerm a q β n =
      t2ScaledPoch q β n * t2RightCoefficient a q n := by
  unfold t2DeformedRightTerm t2RightCoefficient
  rw [div_eq_mul_inv]
  ring

/-- The two fixed auxiliary denominators have a uniform inverse bound. -/
theorem exists_t2AuxDenominatorCoefficient_norm_bound (q : ℂ)
    (hq : sourceDomain q) :
    ∃ C : ℝ, ∀ n : ℕ, ‖t2AuxDenominatorCoefficient q n‖ ≤ C := by
  have hq2 := Heine.norm_sq_lt_one q hq
  obtain ⟨C₁, hC₁⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 2) (q ^ 2) hq2 hq2)
  obtain ⟨C₂, hC₂⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-q ^ 2) (-q) (by first | exact hq | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [sourceDomain] using hq )
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (-q ^ 2) (-q) (by simpa using hq2) (by first | exact hq | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [sourceDomain] using hq ))
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)⁻¹).trans
      (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (-q ^ 2) (-q) 0)⁻¹).trans
      (hC₂ 0)
  refine ⟨C₁ * C₂, ?_⟩
  intro n
  rw [t2AuxDenominatorCoefficient, mul_inv_rev, norm_mul]
  calc
    _ ≤ C₂ * C₁ :=
      mul_le_mul (hC₂ (2 * n)) (hC₁ n)
        (norm_nonneg _) hC₂0
    _ = C₁ * C₂ := by ring

/-- The transformed fixed coefficients have a uniform norm bound. -/
theorem exists_t2RightCoefficient_norm_bound (a q : ℂ)
    (hq : sourceDomain q) :
    ∃ C : ℝ, ∀ n : ℕ, ‖t2RightCoefficient a q n‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ :=
    Entry_1_4_3.exists_finiteQPoch_norm_bound
      (a ^ 2 * q ^ 2) (q ^ 2) (Heine.norm_sq_lt_one q hq)
  obtain ⟨C₂, hC₂⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-q) (-q) (by first | exact hq | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [sourceDomain] using hq )
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (-q) (-q) (by simpa [sourceDomain] using hq) (by first | exact hq | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [sourceDomain] using hq ))
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch
        (a ^ 2 * q ^ 2) (q ^ 2) 0)).trans (hC₁ 0)
  refine ⟨C₁ * C₂, ?_⟩
  intro n
  rw [t2RightCoefficient, norm_mul]
  exact mul_le_mul (hC₁ n) (hC₂ n) (norm_nonneg _) hC₁0

/-- A varying finite product has its elementary exponential bound. -/
theorem norm_t2FinitePoch_le (q β : ℂ)
    (hq : sourceDomain q) (s : ℝ) (hβ : ‖β‖ ≤ s) (n : ℕ) :
    ‖RNotes.Upstream.finiteQPoch β (-q) (2 * n)‖ ≤
      (1 + s) ^ (2 * n) := by
  have heq :
      RNotes.Upstream.finiteQPoch β (-q) (2 * n) =
        Entry_1_3_2.scaledFinitePoch 1 (-β) (-q) (2 * n) := by
    simpa using
      Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
        1 (-β) (-q) (one_ne_zero : (1 : ℂ) ≠ 0) (2 * n)
  have hbound :=
    Entry_1_3_2.norm_scaledFinitePoch_le_general
      1 (-β) (-q)
      (by
        simpa [Entry_1_3_2.chapterDomain, sourceDomain] using hq)
      (2 * n)
  rw [heq]
  rw [norm_neg, norm_one] at hbound
  exact hbound.trans
    (pow_le_pow_left₀ (by positivity) (add_le_add_right hβ 1) (2 * n))

/-- Uniform bound for the scaled singular product in the odd branch. -/
theorem norm_t2ScaledPoch_le (a q : ℂ)
    (hq : sourceDomain q) (haq : ‖a * q‖ < 1)
    (N n : ℕ) :
    ‖t2ScaledPoch q (t2Parameter a q N) n‖ ≤
      (auxiliaryRadius (a * q) q + ‖q ^ 2‖) ^ n := by
  have hbound :=
    Entry_1_3_2.norm_scaledFinitePoch_le_general
      (t2Parameter a q N) (q ^ 2) (-q)
      (by
        simpa [Entry_1_3_2.chapterDomain, sourceDomain] using hq) n
  change
    ‖Entry_1_3_2.scaledFinitePoch
        (t2Parameter a q N) (q ^ 2) (-q) n‖ ≤
      (auxiliaryRadius (a * q) q + ‖q ^ 2‖) ^ n
  exact hbound.trans
    (pow_le_pow_left₀ (by positivity)
      (add_le_add (norm_t2Parameter_le a q hq haq N) le_rfl) n)

/-- A radius small enough for the doubled finite product in the odd branch. -/
noncomputable def t2SmallRadius (a q : ℂ) : ℝ :=
  (1 - ‖a * q‖) / 2

/-- The doubled-product geometric ratio is strictly below one. -/
theorem t2_aux_ratio_lt_one (a q : ℂ)
    (haq : ‖a * q‖ < 1) :
    (1 + t2SmallRadius a q) ^ 2 * ‖a ^ 2 * q ^ 2‖ < 1 := by
  let x : ℝ := ‖a * q‖
  have hx0 : 0 ≤ x := norm_nonneg (a * q)
  have hx1 : x < 1 := haq
  have hδ0 : 0 ≤ (1 - x) / 2 := by linarith
  have hlinear : (1 + (1 - x) / 2) * x < 1 := by
    have hprod : 0 < (1 - x) * (2 - x) :=
      mul_pos (sub_pos.mpr hx1) (by linarith)
    nlinarith
  have hsquare : ((1 + (1 - x) / 2) * x) ^ 2 < 1 :=
    pow_lt_one₀
      (mul_nonneg (by linarith) hx0) hlinear (by norm_num)
  have hnorm : ‖a ^ 2 * q ^ 2‖ = x ^ 2 := by
    dsimp [x]
    rw [show a ^ 2 * q ^ 2 = (a * q) ^ 2 by ring, norm_pow]
  dsimp [t2SmallRadius]
  rw [hnorm]
  nlinarith

/-- Dominated convergence for the odd auxiliary series. -/
theorem tendsto_t2DeformedAuxSeries (a q : ℂ)
    (hq : sourceDomain q) (haq : ‖a * q‖ < 1) :
    Tendsto
      (fun N : ℕ =>
        t2DeformedAuxSeries a q (t2Parameter a q N))
      atTop (𝓝 (t2AuxSeries a q)) := by
  obtain ⟨C, hC⟩ := exists_t2AuxDenominatorCoefficient_norm_bound q hq
  let δ : ℝ := t2SmallRadius a q
  let r : ℝ := (1 + δ) ^ 2 * ‖a ^ 2 * q ^ 2‖
  have hδ0 : 0 ≤ δ := by
    dsimp [δ, t2SmallRadius]
    linarith
  have hδpos : 0 < δ := by
    dsimp [δ, t2SmallRadius]
    linarith
  have hr0 : 0 ≤ r := by
    dsimp [r]
    positivity
  have hr1 : r < 1 := by
    exact t2_aux_ratio_lt_one a q haq
  have hbound : Summable (fun n : ℕ => C * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hsmall :
      ∀ᶠ N : ℕ in atTop, ‖t2Parameter a q N‖ < δ :=
    (tendsto_norm.comp (tendsto_t2Parameter_zero a q hq)).eventually
      (eventually_lt_nhds (by simpa using hδpos))
  have hC0 : 0 ≤ C :=
    (norm_nonneg (t2AuxDenominatorCoefficient q 0)).trans (hC 0)
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖t2DeformedAuxTerm a q (t2Parameter a q N) n‖ ≤
          C * r ^ n := by
    filter_upwards [hsmall] with N hN n
    rw [t2DeformedAuxTerm_eq, norm_mul, norm_mul, norm_pow, mul_assoc]
    have hfinite := norm_t2FinitePoch_le q (t2Parameter a q N)
      hq δ hN.le n
    calc
      _ ≤ (1 + δ) ^ (2 * n) *
            (‖a ^ 2 * q ^ 2‖ ^ n * C) :=
        mul_le_mul hfinite
          (mul_le_mul_of_nonneg_left (hC n)
            (pow_nonneg (norm_nonneg _) n))
          (mul_nonneg (pow_nonneg (norm_nonneg _) n) (norm_nonneg _))
          (pow_nonneg (by linarith) (2 * n))
      _ = C * r ^ n := by
        dsimp [r]
        rw [mul_pow, ← pow_mul]
        ring
  have ht :=
    tendsto_tsum_of_dominated_convergence hbound
      (tendsto_t2DeformedAuxTerm a q hq) hdominated
  simpa [t2DeformedAuxSeries, t2AuxSeries] using ht

/-- Dominated convergence for the transformed odd series. -/
theorem tendsto_t2DeformedRightSeries (a q : ℂ)
    (hq : sourceDomain q) (haq : ‖a * q‖ < 1) :
    Tendsto
      (fun N : ℕ =>
        t2DeformedRightSeries a q (t2Parameter a q N))
      atTop (𝓝 (t2RightSeries a q)) := by
  obtain ⟨C, hC⟩ := exists_t2RightCoefficient_norm_bound a q hq
  let r : ℝ := auxiliaryRadius (a * q) q + ‖q ^ 2‖
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact add_nonneg (auxiliaryRadius_pos (a * q) q hq haq).le
      (norm_nonneg (q ^ 2))
  have hq2le : ‖q ^ 2‖ ≤ ‖q‖ := by
    rw [norm_pow, pow_two]
    exact mul_le_of_le_one_right (norm_nonneg q) hq.le
  have hr1 : r < 1 := by
    dsimp [r]
    exact
      (add_le_add_right hq2le (auxiliaryRadius (a * q) q)).trans_lt
        (auxiliaryRadius_add_norm_q_lt_one (a * q) q hq haq)
  have hbound : Summable (fun n : ℕ => C * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hC0 : 0 ≤ C :=
    (norm_nonneg (t2RightCoefficient a q 0)).trans (hC 0)
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖t2DeformedRightTerm a q (t2Parameter a q N) n‖ ≤
          C * r ^ n := by
    apply Eventually.of_forall
    intro N n
    rw [t2DeformedRightTerm_eq, norm_mul]
    calc
      _ ≤ r ^ n * C :=
        mul_le_mul (norm_t2ScaledPoch_le a q hq haq N n)
          (hC n) (norm_nonneg _) (pow_nonneg hr0 n)
      _ = C * r ^ n := by ring
  have ht :=
    tendsto_tsum_of_dominated_convergence hbound
      (tendsto_t2DeformedRightTerm a q hq) hdominated
  simpa [t2DeformedRightSeries, t2RightSeries] using ht

/-- The fixed denominator in the odd Heine branch is admissible. -/
theorem t2_denominator (q : ℂ) (hq : sourceDomain q) :
    Heine.DenominatorAdmissible (-q ^ 2) (-q) := by
  exact denominatorAdmissible_of_norm_lt_one (-q ^ 2) (-q)
    (by simpa using Heine.norm_sq_lt_one q hq) (by first | exact hq | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [sourceDomain] using hq )

/-- The zero denominator parameter is admissible for the Heine engine. -/
theorem heineZeroDenominator (Q : ℂ) :
    Heine.DenominatorAdmissible 0 Q := by
  intro n
  simp [Entry_1_3_2.finiteQPoch_zero_parameter]

/-- The finite-parameter Heine identity for the odd branch. -/
theorem t2_deformed_identity (a q : ℂ)
    (hq : sourceDomain q) (haq : ‖a * q‖ < 1)
    (hq0 : q ≠ 0) (N : ℕ) :
    qPochhammerInfinity (-q ^ 2) (-q) *
        qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) *
        t2DeformedAuxSeries a q (t2Parameter a q N) =
      qPochhammerInfinity (t2Parameter a q N) (-q) *
        t2DeformedRightSeries a q (t2Parameter a q N) := by
  let β := t2Parameter a q N
  have hβ : β ≠ 0 := t2Parameter_ne_zero a q hq haq hq0 N
  have hβnorm : ‖β‖ < 1 := norm_t2Parameter_lt_one a q hq haq N
  have ht : ‖a ^ 2 * q ^ 2‖ < 1 := by
    rw [show a ^ 2 * q ^ 2 = (a * q) ^ 2 by ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg (a * q)) haq (by norm_num)
  have hzero :
      Heine.DenominatorAdmissible
        (0 * (a ^ 2 * q ^ 2)) ((-q) ^ 2) := by
    simpa only [zero_mul] using heineZeroDenominator ((-q) ^ 2)
  have htrans :=
    Heine.transformation_crossMultiplied
      0 β (-q ^ 2) (-q) (a ^ 2 * q ^ 2)
      (by simpa [Heine.chapterDomain, sourceDomain] using hq)
      hβnorm hβ ht (t2_denominator q hq)
      hzero
  rw [zero_mul,
    t2_heineLeftSeries_eq a q β,
    t2_heineRightSeries_eq a q β hβ] at htrans
  simpa [β, show (-q) ^ 2 = q ^ 2 by ring,
    qPochhammerInfinity, qPochhammerFactor] using htrans

/-- The varying infinite product in the odd branch tends to one. -/
theorem tendsto_t2Product_one (a q : ℂ)
    (hq : sourceDomain q) :
    Tendsto
      (fun N : ℕ =>
        qPochhammerInfinity (t2Parameter a q N) (-q))
      atTop (𝓝 1) := by
  simpa [t2Parameter] using
    tendsto_qPochhammerInfinity_parameter_qpow
      (auxiliaryScale (a * q) q) (-q) (by first | exact hq | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [sourceDomain] using hq )

/-- The limit of the odd-branch Heine transformation. -/
theorem t2_limit_identity (a q : ℂ)
    (hq : sourceDomain q) (haq : ‖a * q‖ < 1)
    (hq0 : q ≠ 0) :
    qPochhammerInfinity (-q ^ 2) (-q) *
        qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) *
        t2AuxSeries a q =
      t2RightSeries a q := by
  have hequality (N : ℕ) :=
    t2_deformed_identity a q hq haq hq0 N
  have hleft :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity (-q ^ 2) (-q) *
            qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) *
            t2DeformedAuxSeries a q (t2Parameter a q N))
        atTop
        (𝓝
          (qPochhammerInfinity (-q ^ 2) (-q) *
            qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) *
            t2AuxSeries a q)) :=
    (tendsto_const_nhds.mul tendsto_const_nhds).mul
      (tendsto_t2DeformedAuxSeries a q hq haq)
  have hright :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity (t2Parameter a q N) (-q) *
            t2DeformedRightSeries a q (t2Parameter a q N))
        atTop (𝓝 (t2RightSeries a q)) := by
    simpa using
      (tendsto_t2Product_one a q hq).mul
        (tendsto_t2DeformedRightSeries a q hq haq)
  exact tendsto_nhds_unique
    (hleft.congr' (Eventually.of_forall hequality)) hright

/-- The source's second summand differs by the single factor `-q`. -/
theorem secondRightTerm_eq_t2RightTerm (a q : ℂ) (n : ℕ) :
    secondRightTerm a q n = (-q) * t2RightTerm a q n := by
  unfold secondRightTerm t2RightTerm
  rw [RNotesQseries.triangular_succ,
    show RNotesQseries.triangular n + (n + 1) =
        (RNotesQseries.triangular n + n) + 1 by omega,
    pow_succ]
  ring

/-- The reindexed source series differs by the same scalar factor. -/
theorem secondRightSeries_eq_t2RightSeries (a q : ℂ) :
    secondRightSeries a q = (-q) * t2RightSeries a q := by
  rw [secondRightSeries, t2RightSeries, ← tsum_mul_left]
  apply tsum_congr
  exact secondRightTerm_eq_t2RightTerm a q

/-- The first Euler factor cannot vanish in the chapter domain. -/
theorem one_sub_q_ne_zero (q : ℂ) (hq : sourceDomain q) :
    1 - q ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  subst q
  norm_num [sourceDomain] at hq

/-- The three products introduced by the odd branch multiply to one. -/
theorem t2_reciprocal_product (q : ℂ) (hq : sourceDomain q) :
    (1 - q) * qPochhammerInfinity (-q) (q ^ 2) *
        qPochhammerInfinity (-q ^ 2) (-q) = 1 := by
  have hq2 := Heine.norm_sq_lt_one q hq
  have hsplit :=
    qPochhammerInfinity_even_odd (-q ^ 2) (-q) (by first | exact hq | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [sourceDomain] using hq )
  have hshift :=
    qPochhammerInfinity_eq_finite_mul_shift q (q ^ 2) hq2 1
  have hmul := qPochhammerInfinity_mul_neg q (q ^ 2) hq2
  have hsplit' :
      qPochhammerInfinity (-q ^ 2) (-q) =
        qPochhammerInfinity (-q ^ 2) (q ^ 2) *
          qPochhammerInfinity (q ^ 3) (q ^ 2) := by
    simpa [show (-q) ^ 2 = q ^ 2 by ring,
      show (-q ^ 2) * (-q) = q ^ 3 by ring] using hsplit
  have hshift' :
      qPochhammerInfinity q (q ^ 2) =
        (1 - q) * qPochhammerInfinity (q ^ 3) (q ^ 2) := by
    simpa [RNotes.Upstream.finiteQPoch_succ,
      show q * (q ^ 2) = q ^ 3 by ring] using hshift
  have hmul' :
      qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (-q) (q ^ 2) =
        qPochhammerInfinity (q ^ 2) (q ^ 4) := by
    simpa [show (q ^ 2) ^ 2 = q ^ 4 by ring] using hmul
  calc
    (1 - q) * qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (-q ^ 2) (-q) =
        qPochhammerInfinity (-q ^ 2) (q ^ 2) *
          (qPochhammerInfinity q (q ^ 2) *
            qPochhammerInfinity (-q) (q ^ 2)) := by
      rw [hsplit', hshift']
      ring
    _ = qPochhammerInfinity (-q ^ 2) (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 4) := by rw [hmul']
    _ = 1 := t1_reciprocal_product q hq

/-- Equation (1.4.4), identifying the odd branch with the second source sum. -/
theorem localOddBranch (a q : ℂ)
    (hq : sourceDomain q) (haq : ‖a * q‖ < 1)
    (hq0 : q ≠ 0) :
    qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) /
          qPochhammerInfinity (-q) (q ^ 2) *
        parityOddSeries (a * q) q =
      -a * secondRightSeries a q := by
  have hq1 := one_sub_q_ne_zero q hq
  have hneg :
      qPochhammerInfinity (-q) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q) (q ^ 2) (by first | exact hq | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [sourceDomain] using hq )
      (Heine.norm_sq_lt_one q hq)
  have hden :
      (1 - q) * qPochhammerInfinity (-q) (q ^ 2) ≠ 0 :=
    mul_ne_zero hq1 hneg
  have hinv :
      ((1 - q) * qPochhammerInfinity (-q) (q ^ 2))⁻¹ =
        qPochhammerInfinity (-q ^ 2) (-q) := by
    apply mul_left_cancel₀ hden
    rw [mul_inv_cancel₀ hden, t2_reciprocal_product q hq]
  have hlimit := t2_limit_identity a q hq haq hq0
  rw [parityOddSeries_eq_t2AuxSeries a q hq1,
    secondRightSeries_eq_t2RightSeries]
  calc
    qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) /
          qPochhammerInfinity (-q) (q ^ 2) *
          (a * q / (1 - q) * t2AuxSeries a q) =
        a * q *
          (((1 - q) * qPochhammerInfinity (-q) (q ^ 2))⁻¹ *
            (qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) *
              t2AuxSeries a q)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
      ring
    _ = a * q *
          (qPochhammerInfinity (-q ^ 2) (-q) *
            (qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) *
              t2AuxSeries a q)) := by rw [hinv]
    _ = a * q * t2RightSeries a q := by
      have hscaled := congrArg (fun z : ℂ => a * q * z) hlimit
      simpa [mul_assoc] using hscaled
    _ = -a * ((-q) * t2RightSeries a q) := by ring

/-! ## Local assembly -/

/-- The printed identity on the disk where the parity intermediates converge. -/
theorem localIdentity (a q : ℂ)
    (hq : sourceDomain q) (haq : ‖a * q‖ < 1)
    (ha0 : a ≠ 0) (hq0 : q ≠ 0) :
    statement a q := by
  rw [statement,
    localParityDecomposition a q hq haq ha0 hq0,
    localEvenBranch a q hq haq ha0 hq0,
    localOddBranch a q hq haq hq0]
  ring

/-! ## Entire dependence on the parameter -/

/-- Euler's entire series for the varying infinite product. -/
noncomputable def eulerParameterTerm (q a : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ RNotesQseries.triangular n /
    RNotes.Upstream.finiteQPoch q q n

/-- Euler's entire series as a function of its parameter. -/
noncomputable def eulerParameterSeries (q a : ℂ) : ℂ :=
  ∑' n : ℕ, eulerParameterTerm q a n

/-- Derivative term of Euler's parameter series. -/
noncomputable def eulerParameterDerivTerm (q a : ℂ) (n : ℕ) : ℂ :=
  (n : ℂ) * a ^ (n - 1) *
      q ^ RNotesQseries.triangular n /
    RNotes.Upstream.finiteQPoch q q n

/-- The polynomial continuation in Entry 1.3.2 reduces to a monomial at `b=0`. -/
theorem scaledFinitePoch_zero_second (a q : ℂ) (n : ℕ) :
    Entry_1_3_2.scaledFinitePoch a 0 q n = a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Entry_1_3_2.scaledFinitePoch_succ, ih, pow_succ]
      ring

/-- Euler's series is exactly the varying q-Pochhammer product. -/
theorem eulerParameterSeries_eq_product (q a : ℂ)
    (hq : sourceDomain q) :
    eulerParameterSeries q a = qPochhammerInfinity (-a * q) q := by
  have hden : Entry_1_3_2.DenominatorAdmissible 0 q := by
    intro n
    simp [Entry_1_3_2.finiteQPoch_zero_parameter]
  have hrem := Entry_1_3_2.removableExtension a 0 q hq hden
  have hseries : Entry_1_3_2.series a 0 q = eulerParameterSeries q a := by
    apply tsum_congr
    intro n
    rw [Entry_1_3_2.extendedTerm, eulerParameterTerm,
      scaledFinitePoch_zero_second]
    simp [Entry_1_3_2.finiteQPoch_zero_parameter]
  rw [Entry_1_3_2.crossMultipliedStatement, zero_mul] at hrem
  rw [hseries] at hrem
  simpa [qPochhammerInfinity, qPochhammerFactor] using hrem.symm

/-- Each Euler-series term has the displayed derivative. -/
theorem hasDerivAt_eulerParameterTerm (q a : ℂ) (n : ℕ) :
    HasDerivAt (fun z : ℂ => eulerParameterTerm q z n)
      (eulerParameterDerivTerm q a n) a := by
  unfold eulerParameterTerm eulerParameterDerivTerm
  convert
    (((hasDerivAt_id a).pow n).mul_const
      (q ^ RNotesQseries.triangular n)).div_const
      (RNotes.Upstream.finiteQPoch q q n) using 1 <;> (try rfl)
  simp only [id_eq]
  ring

/-- Euler's parameter series is entire. -/
theorem differentiable_eulerParameterSeries (q : ℂ)
    (hq : sourceDomain q) :
    Differentiable ℂ (eulerParameterSeries q) := by
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
      (eulerPochhammerInfinity_ne_zero q hq)
  have hC0 : 0 ≤ C :=
    (norm_nonneg (RNotes.Upstream.finiteQPoch q q 0)⁻¹).trans (hC 0)
  intro z
  let R : ℝ := ‖z‖ + 1
  let K : ℝ := 1 + R
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hK0 : 0 ≤ K := le_trans (by norm_num) hK1
  have hzball : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  have hmajor :
      Summable (fun n : ℕ =>
        C * ((n : ℝ) * K ^ n *
          ‖q ^ RNotesQseries.triangular n‖)) :=
    (EntirePochSeries.summable_natCast_mul_pow_mul_triangular
      K q hK0 hq).mul_left C
  have htermMajor :
      Summable (fun n : ℕ =>
        C * (K ^ n * ‖q ^ RNotesQseries.triangular n‖)) :=
    (EntirePochSeries.summable_pow_mul_triangular K q hK0 hq).mul_left C
  have hsumz : Summable (fun n : ℕ => eulerParameterTerm q z n) := by
    apply htermMajor.of_norm_bounded
    intro n
    rw [eulerParameterTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
    have hzK : ‖z‖ ≤ K := by dsimp [K, R]; linarith
    have hpow := pow_le_pow_left₀ (norm_nonneg z) hzK n
    calc
      ‖z‖ ^ n * ‖q ^ RNotesQseries.triangular n‖ *
          ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖ ≤
        K ^ n * ‖q ^ RNotesQseries.triangular n‖ * C := by
          gcongr
          exact hC n
      _ = C * (K ^ n *
          ‖q ^ RNotesQseries.triangular n‖) := by ring
  have hderivBound :
      ∀ n : ℕ, ∀ y : ℂ, y ∈ Metric.ball (0 : ℂ) R →
        ‖eulerParameterDerivTerm q y n‖ ≤
          C * ((n : ℝ) * K ^ n *
            ‖q ^ RNotesQseries.triangular n‖) := by
    intro n y hy
    have hyR : ‖y‖ ≤ R := by
      have := (Metric.mem_ball.mp hy)
      simpa [dist_zero_left] using this.le
    have hyK : ‖y‖ ≤ K := hyR.trans (by dsimp [K]; linarith)
    have hpow₁ : ‖y‖ ^ (n - 1) ≤ K ^ (n - 1) :=
      pow_le_pow_left₀ (norm_nonneg y) hyK (n - 1)
    have hpow₂ : K ^ (n - 1) ≤ K ^ n :=
      pow_le_pow_right₀ hK1 (Nat.sub_le n 1)
    rw [eulerParameterDerivTerm, div_eq_mul_inv,
      norm_mul, norm_mul, norm_mul, norm_pow, norm_natCast]
    calc
      (n : ℝ) * ‖y‖ ^ (n - 1) *
            ‖q ^ RNotesQseries.triangular n‖ *
            ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖ ≤
          (n : ℝ) * K ^ n *
            ‖q ^ RNotesQseries.triangular n‖ * C := by
        gcongr
        exact hpow₁.trans hpow₂
        exact hC n
      _ = C * ((n : ℝ) * K ^ n *
          ‖q ^ RNotesQseries.triangular n‖) := by ring
  exact
    (hasDerivAt_tsum_of_isPreconnected hmajor Metric.isOpen_ball
      (convex_ball (0 : ℂ) R).isPreconnected
      (fun n y _hy => hasDerivAt_eulerParameterTerm q y n)
      hderivBound hzball hsumz hzball).differentiableAt

/-- The forward triangular exponent is at most the square exponent. -/
theorem triangular_le_sq (n : ℕ) :
    RNotesQseries.triangular n ≤ n ^ 2 := by
  have ht := RNotesQseries.two_mul_triangular n
  nlinarith

/-- The quadratic q-tail is bounded by the forward triangular tail. -/
theorem norm_sqPower_le_triangularPower (q : ℂ)
    (hq : sourceDomain q) (n : ℕ) :
    ‖q ^ (n ^ 2)‖ ≤
      ‖q ^ RNotesQseries.triangular n‖ := by
  rw [norm_pow, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (triangular_le_sq n)

/-- Derivative term of the left source series. -/
noncomputable def leftDerivTerm (q a : ℂ) (n : ℕ) : ℂ :=
  EntirePochSeries.parameterDeriv q q n a * q ^ (n ^ 2) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- Each left-series term has the displayed derivative. -/
theorem hasDerivAt_leftTerm (q a : ℂ) (n : ℕ) :
    HasDerivAt (fun z : ℂ => leftTerm z q n)
      (leftDerivTerm q a n) a := by
  unfold leftTerm leftDerivTerm
  convert
    ((EntirePochSeries.hasDerivAt_finiteQPoch_parameter q q a n).mul_const
      (q ^ (n ^ 2))).div_const
      (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n) using 1 <;> (try rfl)

/-- The left source series is entire in `a`. -/
theorem differentiable_leftSeries (q : ℂ) (hq : sourceDomain q) :
    Differentiable ℂ (fun a : ℂ => leftSeries a q) := by
  have hq2 := Heine.norm_sq_lt_one q hq
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 2) (q ^ 2) hq2 hq2)
  have hC0 : 0 ≤ C :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)⁻¹).trans
      (hC 0)
  intro z
  let R : ℝ := ‖z‖ + 1
  let K : ℝ := 1 + R * ‖q‖
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hK1 : 1 ≤ K := by
    dsimp [K]
    linarith [mul_nonneg hR0 (norm_nonneg q)]
  have hK0 : 0 ≤ K := le_trans (by norm_num) hK1
  have hzball : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  have hmajor :
      Summable (fun n : ℕ =>
        C * ((n : ℝ) * K ^ n *
          ‖q ^ RNotesQseries.triangular n‖)) :=
    (EntirePochSeries.summable_natCast_mul_pow_mul_triangular
      K q hK0 hq).mul_left C
  have htermMajor :
      Summable (fun n : ℕ =>
        C * (K ^ n * ‖q ^ RNotesQseries.triangular n‖)) :=
    (EntirePochSeries.summable_pow_mul_triangular K q hK0 hq).mul_left C
  have hsumz : Summable (fun n : ℕ => leftTerm z q n) := by
    apply htermMajor.of_norm_bounded
    intro n
    rw [leftTerm, div_eq_mul_inv, norm_mul, norm_mul]
    have hfinite :=
      EntirePochSeries.norm_finiteQPoch_parameter_le
        q q z R hq hR0 (by dsimp [R]; linarith) n
    have htail := norm_sqPower_le_triangularPower q hq n
    calc
      ‖RNotes.Upstream.finiteQPoch (z * q) q n‖ *
            ‖q ^ (n ^ 2)‖ *
            ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤
          K ^ n * ‖q ^ RNotesQseries.triangular n‖ * C := by
        gcongr
        exact hC n
      _ = C * (K ^ n *
          ‖q ^ RNotesQseries.triangular n‖) := by ring
  have hderivBound :
      ∀ n : ℕ, ∀ y : ℂ, y ∈ Metric.ball (0 : ℂ) R →
        ‖leftDerivTerm q y n‖ ≤
          C * ((n : ℝ) * K ^ n *
            ‖q ^ RNotesQseries.triangular n‖) := by
    intro n y hy
    have hyR : ‖y‖ ≤ R := by
      have := (Metric.mem_ball.mp hy)
      simpa [dist_zero_left] using this.le
    have hderiv := EntirePochSeries.norm_parameterDeriv_le
      q q y R hq hR0 hyR n
    have htail := norm_sqPower_le_triangularPower q hq n
    rw [leftDerivTerm, div_eq_mul_inv, norm_mul, norm_mul]
    calc
      ‖EntirePochSeries.parameterDeriv q q n y‖ *
            ‖q ^ (n ^ 2)‖ *
            ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤
          ((n : ℝ) * ‖q‖ * K ^ n) *
            ‖q ^ RNotesQseries.triangular n‖ * C := by
        gcongr
        exact hC n
      _ ≤ C * ((n : ℝ) * K ^ n *
          ‖q ^ RNotesQseries.triangular n‖) := by
        have hqle : ‖q‖ ≤ 1 := hq.le
        nlinarith [mul_nonneg hC0
          (mul_nonneg
            (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hK0 n))
            (norm_nonneg (q ^ RNotesQseries.triangular n)))]
  exact
    (hasDerivAt_tsum_of_isPreconnected hmajor Metric.isOpen_ball
      (convex_ball (0 : ℂ) R).isPreconnected
      (fun n y _hy => hasDerivAt_leftTerm q y n)
      hderivBound hzball hsumz hzball).differentiableAt

/-- The `q^(2n²)` tail is bounded by a triangular tail with base `q²`. -/
theorem norm_twoSqPower_le_sqBaseTriangular (q : ℂ)
    (hq : sourceDomain q) (n : ℕ) :
    ‖q ^ (2 * n ^ 2)‖ ≤
      ‖(q ^ 2) ^ RNotesQseries.triangular n‖ := by
  have heq : q ^ (2 * n ^ 2) = (q ^ 2) ^ (n ^ 2) := by
    rw [← pow_mul]
  rw [heq]
  simp only [norm_pow]
  exact pow_le_pow_of_le_one (sq_nonneg ‖q‖)
    (by simpa [norm_pow] using (Heine.norm_sq_lt_one q hq).le)
    (triangular_le_sq n)

/-- Derivative term of the first right-side series. -/
noncomputable def firstRightDerivTerm (q a : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n *
      (EntirePochSeries.parameterDeriv (q ^ 2) (q ^ 2) (2 * n) (a ^ 2) *
        (2 * a)) *
      q ^ (2 * n ^ 2) /
    RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n

/-- Each first right-side term has the displayed derivative. -/
theorem hasDerivAt_firstRightTerm (q a : ℂ) (n : ℕ) :
    HasDerivAt (fun z : ℂ => firstRightTerm z q n)
      (firstRightDerivTerm q a n) a := by
  unfold firstRightTerm firstRightDerivTerm
  convert
    ((((EntirePochSeries.hasDerivAt_finiteQPoch_square_parameter
      (q ^ 2) (q ^ 2) a (2 * n)).const_mul ((-1 : ℂ) ^ n)).mul_const
        (q ^ (2 * n ^ 2))).div_const
        (RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n)) using 1 <;> (try rfl)

/-- The first right-side series is entire in `a`. -/
theorem differentiable_firstRightSeries (q : ℂ) (hq : sourceDomain q) :
    Differentiable ℂ (fun a : ℂ => firstRightSeries a q) := by
  have hq2 := Heine.norm_sq_lt_one q hq
  have hq4 := norm_q_four_lt_one q hq
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 4) (q ^ 4) hq4
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 4) (q ^ 4) hq4 hq4)
  have hC0 : 0 ≤ C :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) 0)⁻¹).trans
      (hC 0)
  intro z
  let R : ℝ := ‖z‖ + 1
  let K : ℝ := 1 + R ^ 2 * ‖q ^ 2‖
  let L : ℝ := K ^ 2
  let D : ℝ := C * (4 * R * ‖q ^ 2‖)
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hK1 : 1 ≤ K := by
    dsimp [K]
    linarith [mul_nonneg (sq_nonneg R) (norm_nonneg (q ^ 2))]
  have hK0 : 0 ≤ K := le_trans (by norm_num) hK1
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hzball : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  have hmajor :
      Summable (fun n : ℕ =>
        D * ((n : ℝ) * L ^ n *
          ‖(q ^ 2) ^ RNotesQseries.triangular n‖)) :=
    (EntirePochSeries.summable_natCast_mul_pow_mul_triangular
      L (q ^ 2) hL0 hq2).mul_left D
  have htermMajor :
      Summable (fun n : ℕ =>
        C * (L ^ n *
          ‖(q ^ 2) ^ RNotesQseries.triangular n‖)) :=
    (EntirePochSeries.summable_pow_mul_triangular
      L (q ^ 2) hL0 hq2).mul_left C
  have hsumz : Summable (fun n : ℕ => firstRightTerm z q n) := by
    apply htermMajor.of_norm_bounded
    intro n
    have hfinite :=
      EntirePochSeries.norm_finiteQPoch_parameter_le
        (q ^ 2) (q ^ 2) (z ^ 2) (R ^ 2) hq2 (sq_nonneg R)
        (by rw [norm_pow]; gcongr; dsimp [R]; linarith) (2 * n)
    have htail := norm_twoSqPower_le_sqBaseTriangular q hq n
    have hsign : ‖(-1 : ℂ) ^ n‖ = 1 := by
      rw [norm_pow, norm_neg, norm_one, one_pow]
    rw [firstRightTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_mul,
      hsign, one_mul]
    have hKL : K ^ (2 * n) = L ^ n := by
      dsimp [L]
      rw [← pow_mul]
    rw [hKL] at hfinite
    calc
      ‖RNotes.Upstream.finiteQPoch
            (z ^ 2 * q ^ 2) (q ^ 2) (2 * n)‖ *
            ‖q ^ (2 * n ^ 2)‖ *
            ‖(RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n)⁻¹‖ ≤
          L ^ n *
            ‖(q ^ 2) ^ RNotesQseries.triangular n‖ * C := by
        gcongr
        exact hC n
      _ = C * (L ^ n *
          ‖(q ^ 2) ^ RNotesQseries.triangular n‖) := by ring
  have hderivBound :
      ∀ n : ℕ, ∀ y : ℂ, y ∈ Metric.ball (0 : ℂ) R →
        ‖firstRightDerivTerm q y n‖ ≤
          D * ((n : ℝ) * L ^ n *
            ‖(q ^ 2) ^ RNotesQseries.triangular n‖) := by
    intro n y hy
    have hyR : ‖y‖ ≤ R := by
      have := (Metric.mem_ball.mp hy)
      simpa [dist_zero_left] using this.le
    have hderiv := EntirePochSeries.norm_squareParameterDeriv_le
      (q ^ 2) (q ^ 2) y R hq2 hR0 hyR (2 * n)
    have hderiv' :
        ‖EntirePochSeries.parameterDeriv
              (q ^ 2) (q ^ 2) (2 * n) (y ^ 2)‖ * ‖2 * y‖ ≤
          (((2 * n : ℕ) : ℝ) * ‖q ^ 2‖ *
            (1 + R ^ 2 * ‖q ^ 2‖) ^ (2 * n)) * (2 * R) := by
      simpa only [norm_mul] using hderiv
    have htail := norm_twoSqPower_le_sqBaseTriangular q hq n
    have hsign : ‖(-1 : ℂ) ^ n‖ = 1 := by
      rw [norm_pow, norm_neg, norm_one, one_pow]
    rw [firstRightDerivTerm, div_eq_mul_inv,
      norm_mul, norm_mul, norm_mul, norm_mul, hsign, one_mul]
    have hKL : K ^ (2 * n) = L ^ n := by
      dsimp [L]
      rw [← pow_mul]
    rw [hKL] at hderiv
    rw [hKL] at hderiv'
    calc
      ‖EntirePochSeries.parameterDeriv
              (q ^ 2) (q ^ 2) (2 * n) (y ^ 2)‖ * ‖2 * y‖ *
            ‖q ^ (2 * n ^ 2)‖ *
            ‖(RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n)⁻¹‖ ≤
          (((2 * n : ℕ) : ℝ) * ‖q ^ 2‖ * L ^ n) * (2 * R) *
            ‖(q ^ 2) ^ RNotesQseries.triangular n‖ * C := by
        gcongr
        exact hC n
      _ = D * ((n : ℝ) * L ^ n *
          ‖(q ^ 2) ^ RNotesQseries.triangular n‖) := by
        dsimp [D]
        push_cast
        ring
  exact
    (hasDerivAt_tsum_of_isPreconnected hmajor Metric.isOpen_ball
      (convex_ball (0 : ℂ) R).isPreconnected
      (fun n y _hy => hasDerivAt_firstRightTerm q y n)
      hderivBound hzball hsumz hzball).differentiableAt

/-- The shifted triangular tail is bounded by the unshifted one. -/
theorem norm_negPower_triangular_succ_le (q : ℂ)
    (hq : sourceDomain q) (n : ℕ) :
    ‖(-q) ^ RNotesQseries.triangular (n + 1)‖ ≤
      ‖q ^ RNotesQseries.triangular n‖ := by
  rw [norm_pow, norm_neg, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le
    (by rw [RNotesQseries.triangular_succ]; omega)

/-- Derivative term of the second right-side series. -/
noncomputable def secondRightDerivTerm (q a : ℂ) (n : ℕ) : ℂ :=
  (EntirePochSeries.parameterDeriv (q ^ 2) (q ^ 2) n (a ^ 2) *
      (2 * a)) *
      (-q) ^ RNotesQseries.triangular (n + 1) /
    RNotes.Upstream.finiteQPoch (-q) (-q) n

/-- Each second right-side term has the displayed derivative. -/
theorem hasDerivAt_secondRightTerm (q a : ℂ) (n : ℕ) :
    HasDerivAt (fun z : ℂ => secondRightTerm z q n)
      (secondRightDerivTerm q a n) a := by
  unfold secondRightTerm secondRightDerivTerm
  convert
    ((EntirePochSeries.hasDerivAt_finiteQPoch_square_parameter
      (q ^ 2) (q ^ 2) a n).mul_const
        ((-q) ^ RNotesQseries.triangular (n + 1))).div_const
        (RNotes.Upstream.finiteQPoch (-q) (-q) n) using 1 <;> (try rfl)

/-- The second right-side series is entire in `a`. -/
theorem differentiable_secondRightSeries (q : ℂ) (hq : sourceDomain q) :
    Differentiable ℂ (fun a : ℂ => secondRightSeries a q) := by
  have hq2 := Heine.norm_sq_lt_one q hq
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-q) (-q) (by first | exact hq | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [sourceDomain] using hq )
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (-q) (-q) (by simpa [sourceDomain] using hq) (by first | exact hq | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [sourceDomain] using hq ))
  have hC0 : 0 ≤ C :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (-q) (-q) 0)⁻¹).trans (hC 0)
  intro z
  let R : ℝ := ‖z‖ + 1
  let K : ℝ := 1 + R ^ 2 * ‖q ^ 2‖
  let D : ℝ := C * (2 * R * ‖q ^ 2‖)
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hK1 : 1 ≤ K := by
    dsimp [K]
    linarith [mul_nonneg (sq_nonneg R) (norm_nonneg (q ^ 2))]
  have hK0 : 0 ≤ K := le_trans (by norm_num) hK1
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hzball : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  have hmajor :
      Summable (fun n : ℕ =>
        D * ((n : ℝ) * K ^ n *
          ‖q ^ RNotesQseries.triangular n‖)) :=
    (EntirePochSeries.summable_natCast_mul_pow_mul_triangular
      K q hK0 hq).mul_left D
  have htermMajor :
      Summable (fun n : ℕ =>
        C * (K ^ n * ‖q ^ RNotesQseries.triangular n‖)) :=
    (EntirePochSeries.summable_pow_mul_triangular K q hK0 hq).mul_left C
  have hsumz : Summable (fun n : ℕ => secondRightTerm z q n) := by
    apply htermMajor.of_norm_bounded
    intro n
    have hfinite :=
      EntirePochSeries.norm_finiteQPoch_parameter_le
        (q ^ 2) (q ^ 2) (z ^ 2) (R ^ 2) hq2 (sq_nonneg R)
        (by rw [norm_pow]; gcongr; dsimp [R]; linarith) n
    have htail := norm_negPower_triangular_succ_le q hq n
    rw [secondRightTerm, div_eq_mul_inv, norm_mul, norm_mul]
    calc
      ‖RNotes.Upstream.finiteQPoch
            (z ^ 2 * q ^ 2) (q ^ 2) n‖ *
            ‖(-q) ^ RNotesQseries.triangular (n + 1)‖ *
            ‖(RNotes.Upstream.finiteQPoch (-q) (-q) n)⁻¹‖ ≤
          K ^ n * ‖q ^ RNotesQseries.triangular n‖ * C := by
        gcongr
        exact hC n
      _ = C * (K ^ n *
          ‖q ^ RNotesQseries.triangular n‖) := by ring
  have hderivBound :
      ∀ n : ℕ, ∀ y : ℂ, y ∈ Metric.ball (0 : ℂ) R →
        ‖secondRightDerivTerm q y n‖ ≤
          D * ((n : ℝ) * K ^ n *
            ‖q ^ RNotesQseries.triangular n‖) := by
    intro n y hy
    have hyR : ‖y‖ ≤ R := by
      have := (Metric.mem_ball.mp hy)
      simpa [dist_zero_left] using this.le
    have hderiv := EntirePochSeries.norm_squareParameterDeriv_le
      (q ^ 2) (q ^ 2) y R hq2 hR0 hyR n
    have hderiv' :
        ‖EntirePochSeries.parameterDeriv
              (q ^ 2) (q ^ 2) n (y ^ 2)‖ * ‖2 * y‖ ≤
          ((n : ℝ) * ‖q ^ 2‖ * K ^ n) * (2 * R) := by
      simpa only [norm_mul] using hderiv
    have htail := norm_negPower_triangular_succ_le q hq n
    rw [secondRightDerivTerm, div_eq_mul_inv,
      norm_mul, norm_mul, norm_mul]
    calc
      ‖EntirePochSeries.parameterDeriv
              (q ^ 2) (q ^ 2) n (y ^ 2)‖ * ‖2 * y‖ *
            ‖(-q) ^ RNotesQseries.triangular (n + 1)‖ *
            ‖(RNotes.Upstream.finiteQPoch (-q) (-q) n)⁻¹‖ ≤
          ((n : ℝ) * ‖q ^ 2‖ * K ^ n) * (2 * R) *
            ‖q ^ RNotesQseries.triangular n‖ * C := by
        gcongr
        exact hC n
      _ = D * ((n : ℝ) * K ^ n *
          ‖q ^ RNotesQseries.triangular n‖) := by
        dsimp [D]
        ring
  exact
    (hasDerivAt_tsum_of_isPreconnected hmajor Metric.isOpen_ball
      (convex_ball (0 : ℂ) R).isPreconnected
      (fun n y _hy => hasDerivAt_secondRightTerm q y n)
      hderivBound hzball hsumz hzball).differentiableAt

/-! ## The zero-base endpoint -/

/-- Every positive-index left summand vanishes at `q=0`. -/
theorem leftTerm_q_zero_succ (a : ℂ) (n : ℕ) :
    leftTerm a 0 (n + 1) = 0 := by
  simp [leftTerm]

/-- Every positive-index first-right summand vanishes at `q=0`. -/
theorem firstRightTerm_q_zero_succ (a : ℂ) (n : ℕ) :
    firstRightTerm a 0 (n + 1) = 0 := by
  have hpos : 2 * (n + 1) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (by omega))
  simp [firstRightTerm, hpos]

/-- Every second-right summand vanishes at `q=0`. -/
theorem secondRightTerm_q_zero (a : ℂ) (n : ℕ) :
    secondRightTerm a 0 n = 0 := by
  have hpos : RNotesQseries.triangular (n + 1) ≠ 0 := by
    rw [RNotesQseries.triangular_succ]
    omega
  simp [secondRightTerm, hpos]

/-- The source-left series has value one at zero base. -/
@[simp] theorem leftSeries_q_zero (a : ℂ) :
    leftSeries a 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_q_zero_succ a n

/-- The first right-side series has value one at zero base. -/
@[simp] theorem firstRightSeries_q_zero (a : ℂ) :
    firstRightSeries a 0 = 1 := by
  rw [firstRightSeries, tsum_eq_single 0]
  · simp [firstRightTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact firstRightTerm_q_zero_succ a n

/-- The second right-side series vanishes at zero base. -/
@[simp] theorem secondRightSeries_q_zero (a : ℂ) :
    secondRightSeries a 0 = 0 := by
  rw [secondRightSeries]
  simp_rw [secondRightTerm_q_zero]
  exact tsum_zero

/-! ## Analytic continuation -/

/-- The entire continuation of the left side, with Euler's series replacing
the varying infinite product. -/
noncomputable def leftEntireFunction (q a : ℂ) : ℂ :=
  eulerParameterSeries q a / qPochhammerInfinity (-q) q * leftSeries a q

/-- The entire function represented by the right side. -/
noncomputable def rightEntireFunction (q a : ℂ) : ℂ :=
  firstRightSeries a q - a * secondRightSeries a q

/-- Euler's series makes the continued left side equal to the printed one. -/
theorem leftEntireFunction_eq_printed (q a : ℂ) (hq : sourceDomain q) :
    leftEntireFunction q a =
      qPochhammerInfinity (-a * q) q /
          qPochhammerInfinity (-q) q * leftSeries a q := by
  rw [leftEntireFunction, eulerParameterSeries_eq_product q a hq]

/-- The continued left side is entire in `a`. -/
theorem differentiable_leftEntireFunction (q : ℂ) (hq : sourceDomain q) :
    Differentiable ℂ (leftEntireFunction q) := by
  exact
    ((differentiable_eulerParameterSeries q hq).div_const
      (qPochhammerInfinity (-q) q)).mul
      (differentiable_leftSeries q hq)

/-- The right side is entire in `a`. -/
theorem differentiable_rightEntireFunction (q : ℂ) (hq : sourceDomain q) :
    Differentiable ℂ (rightEntireFunction q) := by
  exact
    (differentiable_firstRightSeries q hq).sub
      (differentiable_id.mul (differentiable_secondRightSeries q hq))

/-- On the punctured local disk, the two entire functions agree by the
parity-split Heine argument. -/
theorem eventually_leftEntireFunction_eq_rightEntireFunction
    (q : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) :
    ∀ᶠ a in 𝓝[≠] (0 : ℂ),
      leftEntireFunction q a = rightEntireFunction q a := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with a ha
  intro ha0
  have ha_ne : a ≠ 0 := by simpa using ha0
  have ha_norm : ‖a‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using ha
  have haq : ‖a * q‖ < 1 := by
    rw [norm_mul]
    calc
      ‖a‖ * ‖q‖ ≤ ‖a‖ * 1 :=
        mul_le_mul_of_nonneg_left hq.le (norm_nonneg a)
      _ = ‖a‖ := mul_one _
      _ < 1 := ha_norm
  have hlocal := localIdentity a q hq haq ha_ne hq0
  rw [statement] at hlocal
  rw [leftEntireFunction_eq_printed q a hq, rightEntireFunction]
  exact hlocal

/-- Analytic continuation removes the auxiliary restriction `‖a*q‖ < 1`. -/
theorem entireIdentity_of_ne_zero (a q : ℂ)
    (hq : sourceDomain q) (hq0 : q ≠ 0) :
    statement a q := by
  have hleft : AnalyticOnNhd ℂ (leftEntireFunction q) Set.univ :=
    (differentiable_leftEntireFunction q hq).differentiableOn.analyticOnNhd
      isOpen_univ
  have hright : AnalyticOnNhd ℂ (rightEntireFunction q) Set.univ :=
    (differentiable_rightEntireFunction q hq).differentiableOn.analyticOnNhd
      isOpen_univ
  have hfun : leftEntireFunction q = rightEntireFunction q :=
    AnalyticOnNhd.eq_of_frequently_eq hleft hright
      (eventually_leftEntireFunction_eq_rightEntireFunction q hq hq0).frequently
  have ha := congrFun hfun a
  rw [leftEntireFunction_eq_printed q a hq, rightEntireFunction] at ha
  exact ha

/-- Entry 1.4.6 on the full chapter domain.  The proof first establishes the
identity locally through the parity-split Heine transformations and then
continues both sides as entire functions of `a`. -/
theorem identity (a q : ℂ) (hq : sourceDomain q) :
    statement a q := by
  by_cases hq0 : q = 0
  · subst q
    simp [statement, qPochhammerInfinity, qPochhammerFactor]
  · exact entireIdentity_of_ne_zero a q hq hq0

end RNotes.PartII.Chapter01.Entry_1_4_6


