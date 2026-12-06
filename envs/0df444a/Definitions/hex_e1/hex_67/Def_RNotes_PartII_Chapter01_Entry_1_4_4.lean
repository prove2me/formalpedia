-- Prove2me | Definitions.hex_e1.hex_67.Def_RNotes_PartII_Chapter01_Entry_1_4_4
-- name    : RNotes_PartII_Chapter01_Entry_1_4_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:30:15.407069+00:00
-- url     : https://prove2.me/theorems/e1674f46-cf68-549f-8c6b-f1285b63056e
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_4_4
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_4_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 66 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_4_4 of the rnote repository at 163a232e.

import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.4

The source sets `h = 2` and `A = 0` in Theorem 1.2.1, lets the parameter
`B` tend to zero, and then sets `t = a*q²` and `C = b*q`.

The proof below realizes `B → 0` along a uniformly small nonzero geometric
sequence.  The two deformed series have geometric majorants, so dominated
convergence gives the source identity.  The endpoint `q = 0` is evaluated
directly.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_4

open RNotes
open Filter
open scoped Topology

/-- The chapter convention and the two printed local norm conditions. -/
def sourceDomain (a b q : ℂ) : Prop :=
  ‖q‖ < 1 ∧ ‖a‖ < 1 ∧ ‖b‖ < 1

/-- The summand on the left side of Entry 1.4.4. -/
noncomputable def leftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (a * q ^ 2) ^ n /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (b * q) q (2 * n))

/-- The series on the left side of Entry 1.4.4. -/
noncomputable def leftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a b q n

/-- The numerator summand on the right side of Entry 1.4.4. -/
noncomputable def rightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n *
      RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n *
      b ^ n * q ^ RNotesQseries.triangular n /
    RNotes.Upstream.finiteQPoch q q n

/-- The numerator series on the right side of Entry 1.4.4. -/
noncomputable def rightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm a b q n

/-- The denominator-cleared source identity. -/
noncomputable def crossMultipliedStatement (a b q : ℂ) : Prop :=
  qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
      qPochhammerInfinity (b * q) q *
      leftSeries a b q =
    rightSeries a b q

/-- The quotient identity exactly as printed. -/
noncomputable def regularLocusStatement (a b q : ℂ) : Prop :=
  leftSeries a b q =
    rightSeries a b q /
      (qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
        qPochhammerInfinity (b * q) q)

/-! ## Source-domain consequences -/

/-- The product parameter `a*q²` lies in the open unit disk. -/
theorem norm_aq2_lt_one (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    ‖a * q ^ 2‖ < 1 := by
  rw [norm_mul, norm_pow]
  have hq2 : ‖q‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hsource.1.le
  calc
    ‖a‖ * ‖q‖ ^ 2 ≤ ‖a‖ * 1 :=
      mul_le_mul_of_nonneg_left hq2 (norm_nonneg a)
    _ = ‖a‖ := by ring
    _ < 1 := hsource.2.1

/-- The product parameter `b*q` lies in the open unit disk. -/
theorem norm_bq_lt_one (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    ‖b * q‖ < 1 := by
  rw [norm_mul]
  calc
    ‖b‖ * ‖q‖ ≤ ‖b‖ * 1 :=
      mul_le_mul_of_nonneg_left hsource.1.le (norm_nonneg b)
    _ = ‖b‖ := by ring
    _ < 1 := hsource.2.2

/-- The squared base lies in the open unit disk. -/
theorem norm_q_sq_lt_one (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    ‖q ^ 2‖ < 1 :=
  Heine.norm_sq_lt_one q hsource.1

/-- Every finite `(b*q;q)_{2n}` denominator is nonzero. -/
theorem bq_denominatorAdmissible (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Heine.DenominatorAdmissible (b * q) q := by
  intro n
  apply finiteQPoch_ne_zero_of_factors
  intro k
  rw [qPochhammerFactor]
  apply sub_ne_zero.mpr
  intro hfactor
  have hnorm : ‖b * q‖ * ‖q‖ ^ k = 1 := by
    rw [← norm_pow, ← norm_mul, ← hfactor]
    simp
  have hpow : ‖q‖ ^ k ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hsource.1.le
  have hlt : ‖b * q‖ * ‖q‖ ^ k < 1 := by
    calc
      _ ≤ ‖b * q‖ * 1 :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg (b * q))
      _ = ‖b * q‖ := by ring
      _ < 1 := norm_bq_lt_one a b q hsource
  exact (ne_of_lt hlt) hnorm

/-! ## A uniformly small nonzero `B` parameter -/

/--
Entry 1.4.3's auxiliary radius, specialized so its two controlled norms are
`‖a*q²‖` and `‖b*q‖`.
-/
noncomputable def auxiliaryRadius (a b q : ℂ) : ℝ :=
  Entry_1_4_3.auxiliaryRadius (a * q) b q

/-- The positive real radius as a complex number. -/
noncomputable def auxiliaryScale (a b q : ℂ) : ℂ :=
  (auxiliaryRadius a b q : ℝ)

/-- The nonzero sequence along which the Heine parameter `B` tends to zero. -/
noncomputable def auxiliaryParameter (a b q : ℂ) (N : ℕ) : ℂ :=
  auxiliaryScale a b q * q ^ N

/-- The specialized parameters satisfy Entry 1.4.3's source domain. -/
theorem auxiliarySourceDomain (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Entry_1_4_3.sourceDomain (a * q) b q := by
  refine ⟨hsource.1, ?_, hsource.2.2⟩
  simpa [mul_assoc, pow_two] using norm_aq2_lt_one a b q hsource

/-- The auxiliary radius is positive. -/
theorem auxiliaryRadius_pos (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    0 < auxiliaryRadius a b q :=
  Entry_1_4_3.auxiliaryRadius_pos
    (a * q) b q (auxiliarySourceDomain a b q hsource)

/-- The auxiliary radius is below one. -/
theorem auxiliaryRadius_lt_one (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    auxiliaryRadius a b q < 1 :=
  Entry_1_4_3.auxiliaryRadius_lt_one
    (a * q) b q (auxiliarySourceDomain a b q hsource)

/-- The scaled-polynomial geometric ratio is below one. -/
theorem auxiliaryRadius_add_norm_bq_lt_one (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    auxiliaryRadius a b q + ‖b * q‖ < 1 :=
  Entry_1_4_3.auxiliaryRadius_add_norm_bq_lt_one
    (a * q) b q (auxiliarySourceDomain a b q hsource)

/--
The geometric ratio controlling the even-index finite product on the source
left is below one.
-/
theorem one_add_auxiliaryRadius_sq_mul_norm_aq2_lt_one
    (a b q : ℂ) (hsource : sourceDomain a b q) :
    (1 + auxiliaryRadius a b q) ^ 2 * ‖a * q ^ 2‖ < 1 := by
  let M : ℝ := max ‖a * q ^ 2‖ ‖b * q‖
  have hM0 : 0 ≤ M := by
    dsimp [M]
    exact le_max_of_le_left (norm_nonneg (a * q ^ 2))
  have hM1 : M < 1 := by
    exact max_lt (norm_aq2_lt_one a b q hsource)
      (norm_bq_lt_one a b q hsource)
  have hx : ‖a * q ^ 2‖ ≤ M := le_max_left _ _
  have hrho :
      auxiliaryRadius a b q = (1 - M) / 2 := by
    unfold auxiliaryRadius Entry_1_4_3.auxiliaryRadius
    congr 2
    simp [M, mul_assoc, pow_two]
  have hfactor :
      0 < (1 - M) ^ 2 * (4 - M) :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr hM1)) (by linarith)
  have hnonneg : 0 ≤ (1 + auxiliaryRadius a b q) ^ 2 := by positivity
  have hle :
      (1 + auxiliaryRadius a b q) ^ 2 * ‖a * q ^ 2‖ ≤
        (1 + auxiliaryRadius a b q) ^ 2 * M :=
    mul_le_mul_of_nonneg_left hx hnonneg
  rw [hrho] at hle ⊢
  nlinarith

/-- The complex auxiliary scale has norm equal to the real radius. -/
theorem norm_auxiliaryScale (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    ‖auxiliaryScale a b q‖ = auxiliaryRadius a b q := by
  rw [auxiliaryScale, Complex.norm_real, Real.norm_of_nonneg]
  exact (auxiliaryRadius_pos a b q hsource).le

/-- Every auxiliary parameter has norm at most the radius. -/
theorem norm_auxiliaryParameter_le (a b q : ℂ)
    (hsource : sourceDomain a b q) (N : ℕ) :
    ‖auxiliaryParameter a b q N‖ ≤ auxiliaryRadius a b q := by
  rw [auxiliaryParameter, norm_mul, norm_pow,
    norm_auxiliaryScale a b q hsource]
  have hpow : ‖q‖ ^ N ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hsource.1.le
  simpa using mul_le_mul_of_nonneg_left hpow
    (auxiliaryRadius_pos a b q hsource).le

/-- Every auxiliary parameter lies in the open unit disk. -/
theorem norm_auxiliaryParameter_lt_one (a b q : ℂ)
    (hsource : sourceDomain a b q) (N : ℕ) :
    ‖auxiliaryParameter a b q N‖ < 1 :=
  (norm_auxiliaryParameter_le a b q hsource N).trans_lt
    (auxiliaryRadius_lt_one a b q hsource)

/-- If `q` is nonzero, every auxiliary parameter is nonzero. -/
theorem auxiliaryParameter_ne_zero (a b q : ℂ)
    (hsource : sourceDomain a b q) (hq0 : q ≠ 0) (N : ℕ) :
    auxiliaryParameter a b q N ≠ 0 := by
  apply mul_ne_zero
  · rw [auxiliaryScale]
    exact_mod_cast (ne_of_gt (auxiliaryRadius_pos a b q hsource))
  · exact pow_ne_zero N hq0

/-- The auxiliary parameters tend to zero. -/
theorem tendsto_auxiliaryParameter_zero (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Tendsto (auxiliaryParameter a b q) atTop (𝓝 0) := by
  have ht :
      Tendsto
        (fun N : ℕ => auxiliaryScale a b q * q ^ N)
        atTop (𝓝 (auxiliaryScale a b q * 0)) :=
    tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hsource.1)
  first | exact ht | (have hsimpa_aux := ht; simp [auxiliaryParameter] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := ht; simp [auxiliaryParameter] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [auxiliaryParameter] using ht

/-! ## The two deformed series -/

/-- Polynomial form of `(b*q/B;q)_n B^n`. -/
noncomputable def scaledParameterPoch
    (b q B : ℂ) (n : ℕ) : ℂ :=
  Entry_1_3_2.scaledFinitePoch B (-b * q) q n

/-- The source-left series before `B → 0`. -/
noncomputable def deformedLeftTerm
    (a b q B : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch B q (2 * n) *
      (a * q ^ 2) ^ n /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (b * q) q (2 * n))

/-- The corresponding deformed series. -/
noncomputable def deformedLeftSeries (a b q B : ℂ) : ℂ :=
  ∑' n : ℕ, deformedLeftTerm a b q B n

/-- The source-right series before `B → 0`. -/
noncomputable def deformedRightTerm
    (a b q B : ℂ) (n : ℕ) : ℂ :=
  scaledParameterPoch b q B n *
      RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n /
    RNotes.Upstream.finiteQPoch q q n

/-- The corresponding deformed series. -/
noncomputable def deformedRightSeries (a b q B : ℂ) : ℂ :=
  ∑' n : ℕ, deformedRightTerm a b q B n

/-- Away from `B=0`, the polynomial is `(b*q/B;q)_n B^n`. -/
theorem finitePoch_mul_pow_eq_scaledParameterPoch
    (b q B : ℂ) (hB : B ≠ 0) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (b * q / B) q n * B ^ n =
      scaledParameterPoch b q B n := by
  simpa [scaledParameterPoch] using
    Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
      B (-b * q) q hB n

/-- The polynomial's value at zero is the source's signed triangular power. -/
theorem scaledParameterPoch_zero (b q : ℂ) (n : ℕ) :
    scaledParameterPoch b q 0 n =
      (-1 : ℂ) ^ n * b ^ n *
        q ^ RNotesQseries.triangular n := by
  induction n with
  | zero =>
      simp [scaledParameterPoch, Entry_1_3_2.scaledFinitePoch]
  | succ n ih =>
      rw [scaledParameterPoch,
        Entry_1_3_2.scaledFinitePoch_succ]
      change
        scaledParameterPoch b q 0 n *
            (0 + -b * q * q ^ n) =
          (-1 : ℂ) ^ (n + 1) * b ^ (n + 1) *
            q ^ RNotesQseries.triangular (n + 1)
      rw [ih, RNotesQseries.triangular_succ, pow_add]
      simp only [zero_add]
      rw [Nat.succ_eq_add_one, pow_add]
      simp only [pow_one]
      ring

/-- The left Heine term is the deformed source-left term. -/
theorem heine_leftTerm_eq_deformedLeftTerm
    (a b q B : ℂ) (n : ℕ) :
    Heine.leftTerm 0 B (b * q) q (a * q ^ 2) n =
      deformedLeftTerm a b q B n := by
  unfold Heine.leftTerm deformedLeftTerm
  simp [Entry_1_3_2.finiteQPoch_zero_parameter]
  ring

/-- The transformed Heine term is the polynomially deformed right term. -/
theorem heine_rightTerm_eq_deformedRightTerm
    (a b q B : ℂ) (hB : B ≠ 0) (n : ℕ) :
    Heine.rightTerm 0 B (b * q) q (a * q ^ 2) n =
      deformedRightTerm a b q B n := by
  unfold Heine.rightTerm deformedRightTerm
  rw [show 0 * (a * q ^ 2) = 0 by ring,
    Entry_1_3_2.finiteQPoch_zero_parameter]
  simp only [mul_one]
  have hscaled :=
    finitePoch_mul_pow_eq_scaledParameterPoch b q B hB n
  calc
    RNotes.Upstream.finiteQPoch (b * q / B) q n *
          RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n /
          RNotes.Upstream.finiteQPoch q q n *
          B ^ n =
        (RNotes.Upstream.finiteQPoch (b * q / B) q n * B ^ n) *
          RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n /
          RNotes.Upstream.finiteQPoch q q n := by ring
    _ = scaledParameterPoch b q B n *
          RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n /
          RNotes.Upstream.finiteQPoch q q n := by rw [hscaled]

/-- Whole-series form of the left termwise specialization. -/
theorem heine_leftSeries_eq_deformedLeftSeries
    (a b q B : ℂ) :
    Heine.leftSeries 0 B (b * q) q (a * q ^ 2) =
      deformedLeftSeries a b q B := by
  apply tsum_congr
  exact heine_leftTerm_eq_deformedLeftTerm a b q B

/-- Whole-series form of the right termwise specialization. -/
theorem heine_rightSeries_eq_deformedRightSeries
    (a b q B : ℂ) (hB : B ≠ 0) :
    Heine.rightSeries 0 B (b * q) q (a * q ^ 2) =
      deformedRightSeries a b q B := by
  apply tsum_congr
  exact heine_rightTerm_eq_deformedRightTerm a b q B hB

/-! ## Coefficient bounds and dominated convergence -/

/-- The fixed inverse denominator coefficient on the source left. -/
noncomputable def leftDenominatorCoefficient (b q : ℂ) (n : ℕ) : ℂ :=
  (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
    RNotes.Upstream.finiteQPoch (b * q) q (2 * n))⁻¹

/-- The fixed coefficient multiplying the polynomial deformation on the right. -/
noncomputable def rightCoefficient (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n /
    RNotes.Upstream.finiteQPoch q q n

/-- The source-left term is a geometric power times its denominator coefficient. -/
theorem leftTerm_eq (a b q : ℂ) (n : ℕ) :
    leftTerm a b q n =
      (a * q ^ 2) ^ n * leftDenominatorCoefficient b q n := by
  unfold leftTerm leftDenominatorCoefficient
  rw [div_eq_mul_inv]

/-- The source-right term is the zero-parameter polynomial times its coefficient. -/
theorem rightTerm_eq (a b q : ℂ) (n : ℕ) :
    rightTerm a b q n =
      scaledParameterPoch b q 0 n * rightCoefficient a q n := by
  rw [scaledParameterPoch_zero]
  unfold rightTerm rightCoefficient
  ring

/-- The deformed left term separates into a varying finite product and a fixed term. -/
theorem deformedLeftTerm_eq (a b q B : ℂ) (n : ℕ) :
    deformedLeftTerm a b q B n =
      RNotes.Upstream.finiteQPoch B q (2 * n) *
        ((a * q ^ 2) ^ n * leftDenominatorCoefficient b q n) := by
  unfold deformedLeftTerm leftDenominatorCoefficient
  rw [div_eq_mul_inv]
  ring

/-- The deformed right term separates into the polynomial and a fixed coefficient. -/
theorem deformedRightTerm_eq (a b q B : ℂ) (n : ℕ) :
    deformedRightTerm a b q B n =
      scaledParameterPoch b q B n * rightCoefficient a q n := by
  unfold deformedRightTerm rightCoefficient
  ring

/-- The source-left denominator coefficients are uniformly bounded. -/
theorem exists_leftDenominatorCoefficient_norm_bound
    (a b q : ℂ) (hsource : sourceDomain a b q) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖leftDenominatorCoefficient b q n‖ ≤ C := by
  have hq2 := norm_q_sq_lt_one a b q hsource
  have hq2inf :
      qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q ^ 2) (q ^ 2) hq2 hq2
  have hbqinf :
      qPochhammerInfinity (b * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (b * q) q (norm_bq_lt_one a b q hsource) hsource.1
  obtain ⟨C₁, hC₁⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2 hq2inf
  obtain ⟨C₂, hC₂⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (b * q) q hsource.1 hbqinf
  have hC₁_nonneg : 0 ≤ C₁ :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)⁻¹).trans
      (hC₁ 0)
  have hC₂_nonneg : 0 ≤ C₂ :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (b * q) q 0)⁻¹).trans
      (hC₂ 0)
  refine ⟨C₁ * C₂, fun n => ?_⟩
  rw [leftDenominatorCoefficient, mul_inv_rev, norm_mul]
  calc
    ‖(RNotes.Upstream.finiteQPoch (b * q) q (2 * n))⁻¹‖ *
          ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤
        C₂ * C₁ :=
      mul_le_mul (hC₂ (2 * n)) (hC₁ n)
        (norm_nonneg _) hC₂_nonneg
    _ = C₁ * C₂ := by ring

/-- The source-right coefficients are uniformly bounded. -/
theorem exists_rightCoefficient_norm_bound
    (a b q : ℂ) (hsource : sourceDomain a b q) :
    ∃ C : ℝ, ∀ n : ℕ, ‖rightCoefficient a q n‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ :=
    Entry_1_4_3.exists_finiteQPoch_norm_bound
      (a * q ^ 2) (q ^ 2) (norm_q_sq_lt_one a b q hsource)
  have heulerInf := eulerPochhammerInfinity_ne_zero q hsource.1
  obtain ⟨C₂, hC₂⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hsource.1 heulerInf
  have hC₁_nonneg : 0 ≤ C₁ :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) 0)).trans
      (hC₁ 0)
  refine ⟨C₁ * C₂, fun n => ?_⟩
  rw [rightCoefficient, div_eq_mul_inv, norm_mul]
  exact mul_le_mul (hC₁ n) (hC₂ n)
    (norm_nonneg _) hC₁_nonneg

/-- The varying finite product tends pointwise to one. -/
theorem tendsto_finite_auxiliaryPoch (a b q : ℂ)
    (hsource : sourceDomain a b q) (m : ℕ) :
    Tendsto
      (fun N : ℕ =>
        RNotes.Upstream.finiteQPoch
          (auxiliaryParameter a b q N) q m)
      atTop (𝓝 1) := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      rw [show (1 : ℂ) = 1 * 1 by ring]
      apply ih.mul
      have ht :=
        (tendsto_auxiliaryParameter_zero a b q hsource).mul_const
          (q ^ m)
      simpa using tendsto_const_nhds.sub ht

/-- The polynomial deformation tends pointwise to its zero value. -/
theorem tendsto_scaledParameterPoch (a b q : ℂ)
    (hsource : sourceDomain a b q) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        scaledParameterPoch b q (auxiliaryParameter a b q N) n)
      atTop (𝓝 (scaledParameterPoch b q 0 n)) := by
  unfold scaledParameterPoch Entry_1_3_2.scaledFinitePoch
  apply tendsto_finset_prod (Finset.range n)
  intro k _hk
  convert
    (tendsto_auxiliaryParameter_zero a b q hsource).add_const
      (-b * q * q ^ k) using 1 <;> (try rfl)

/-- The deformed source-left terms converge pointwise. -/
theorem tendsto_deformedLeftTerm (a b q : ℂ)
    (hsource : sourceDomain a b q) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        deformedLeftTerm a b q (auxiliaryParameter a b q N) n)
      atTop (𝓝 (leftTerm a b q n)) := by
  rw [leftTerm_eq]
  simpa [deformedLeftTerm_eq] using
    (tendsto_finite_auxiliaryPoch a b q hsource (2 * n)).mul_const
      ((a * q ^ 2) ^ n * leftDenominatorCoefficient b q n)

/-- The deformed source-right terms converge pointwise. -/
theorem tendsto_deformedRightTerm (a b q : ℂ)
    (hsource : sourceDomain a b q) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        deformedRightTerm a b q (auxiliaryParameter a b q N) n)
      atTop (𝓝 (rightTerm a b q n)) := by
  rw [rightTerm_eq]
  simpa [deformedRightTerm_eq] using
    (tendsto_scaledParameterPoch a b q hsource n).mul_const
      (rightCoefficient a q n)

/-- Uniform exponential bound for the varying finite product. -/
theorem norm_finite_auxiliaryPoch_le
    (a b q : ℂ) (hsource : sourceDomain a b q)
    (N m : ℕ) :
    ‖RNotes.Upstream.finiteQPoch
        (auxiliaryParameter a b q N) q m‖ ≤
      (1 + auxiliaryRadius a b q) ^ m := by
  have heq :
      RNotes.Upstream.finiteQPoch
          (auxiliaryParameter a b q N) q m =
        Entry_1_3_2.scaledFinitePoch
          1 (-auxiliaryParameter a b q N) q m := by
    simpa using
      Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
        1 (-auxiliaryParameter a b q N) q
        (one_ne_zero : (1 : ℂ) ≠ 0) m
  have hbound :=
    Entry_1_3_2.norm_scaledFinitePoch_le_general
      1 (-auxiliaryParameter a b q N) q hsource.1 m
  rw [heq]
  rw [norm_neg, norm_one] at hbound
  exact hbound.trans
    (pow_le_pow_left₀ (by positivity)
      (by linarith [norm_auxiliaryParameter_le a b q hsource N]) m)

/-- Uniform geometric bound for the polynomial deformation. -/
theorem norm_scaledParameterPoch_auxiliary_le
    (a b q : ℂ) (hsource : sourceDomain a b q)
    (N n : ℕ) :
    ‖scaledParameterPoch b q (auxiliaryParameter a b q N) n‖ ≤
      (auxiliaryRadius a b q + ‖b * q‖) ^ n := by
  have hbound :=
    Entry_1_3_2.norm_scaledFinitePoch_le_general
      (auxiliaryParameter a b q N) (-b * q) q hsource.1 n
  change
    ‖Entry_1_3_2.scaledFinitePoch
        (auxiliaryParameter a b q N) (-b * q) q n‖ ≤
      (auxiliaryRadius a b q + ‖b * q‖) ^ n
  have hbound' :
      ‖Entry_1_3_2.scaledFinitePoch
          (auxiliaryParameter a b q N) (-b * q) q n‖ ≤
        (‖auxiliaryParameter a b q N‖ + ‖b * q‖) ^ n := by
    simpa [norm_mul] using hbound
  exact hbound'.trans
    (pow_le_pow_left₀ (by positivity)
      (by linarith [norm_auxiliaryParameter_le a b q hsource N]) n)

/-- Dominated convergence for the deformed source-left series. -/
theorem tendsto_deformedLeftSeries (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Tendsto
      (fun N : ℕ =>
        deformedLeftSeries a b q (auxiliaryParameter a b q N))
      atTop (𝓝 (leftSeries a b q)) := by
  obtain ⟨C, hC⟩ :=
    exists_leftDenominatorCoefficient_norm_bound a b q hsource
  let r : ℝ :=
    (1 + auxiliaryRadius a b q) ^ 2 * ‖a * q ^ 2‖
  have hr0 : 0 ≤ r := by
    dsimp [r]
    positivity
  have hr1 : r < 1 :=
    one_add_auxiliaryRadius_sq_mul_norm_aq2_lt_one
      a b q hsource
  have hbound : Summable (fun n : ℕ => C * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖deformedLeftTerm a b q
            (auxiliaryParameter a b q N) n‖ ≤
          C * r ^ n := by
    apply Eventually.of_forall
    intro N n
    rw [deformedLeftTerm_eq, norm_mul, norm_mul, norm_pow]
    calc
      _ ≤ (1 + auxiliaryRadius a b q) ^ (2 * n) *
            (‖a * q ^ 2‖ ^ n * C) :=
        mul_le_mul
          (norm_finite_auxiliaryPoch_le
            a b q hsource N (2 * n))
          (mul_le_mul_of_nonneg_left (hC n)
            (pow_nonneg (norm_nonneg (a * q ^ 2)) n))
          (mul_nonneg
            (pow_nonneg (norm_nonneg (a * q ^ 2)) n)
            (norm_nonneg (leftDenominatorCoefficient b q n)))
          (pow_nonneg
            (add_nonneg zero_le_one
              (auxiliaryRadius_pos a b q hsource).le) (2 * n))
      _ = C * r ^ n := by
        dsimp [r]
        rw [mul_pow, ← pow_mul]
        ring
  have ht :=
    tendsto_tsum_of_dominated_convergence hbound
      (tendsto_deformedLeftTerm a b q hsource) hdominated
  simpa [deformedLeftSeries, leftSeries] using ht

/-- Dominated convergence for the polynomially deformed right series. -/
theorem tendsto_deformedRightSeries (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Tendsto
      (fun N : ℕ =>
        deformedRightSeries a b q (auxiliaryParameter a b q N))
      atTop (𝓝 (rightSeries a b q)) := by
  obtain ⟨C, hC⟩ :=
    exists_rightCoefficient_norm_bound a b q hsource
  let r : ℝ := auxiliaryRadius a b q + ‖b * q‖
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact add_nonneg (auxiliaryRadius_pos a b q hsource).le
      (norm_nonneg (b * q))
  have hr1 : r < 1 :=
    auxiliaryRadius_add_norm_bq_lt_one a b q hsource
  have hbound : Summable (fun n : ℕ => C * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖deformedRightTerm a b q
            (auxiliaryParameter a b q N) n‖ ≤
          C * r ^ n := by
    apply Eventually.of_forall
    intro N n
    rw [deformedRightTerm_eq, norm_mul]
    calc
      _ ≤ r ^ n * C :=
        mul_le_mul
          (norm_scaledParameterPoch_auxiliary_le
            a b q hsource N n)
          (hC n) (norm_nonneg _) (pow_nonneg hr0 n)
      _ = C * r ^ n := by ring
  have ht :=
    tendsto_tsum_of_dominated_convergence hbound
      (tendsto_deformedRightTerm a b q hsource) hdominated
  simpa [deformedRightSeries, rightSeries] using ht

/-! ## Heine specialization and passage to the limit -/

/--
For every nonzero auxiliary parameter, the denominator-cleared Heine
transformation is exactly the equality between the two deformed source
series.  This is the finite-parameter identity whose limit is Entry 1.4.4.
-/
theorem heine_deformed_identity (a b q : ℂ)
    (hsource : sourceDomain a b q) (hq0 : q ≠ 0) (N : ℕ) :
    qPochhammerInfinity (b * q) q *
        qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
        deformedLeftSeries a b q (auxiliaryParameter a b q N) =
      qPochhammerInfinity (auxiliaryParameter a b q N) q *
        deformedRightSeries a b q (auxiliaryParameter a b q N) := by
  let B := auxiliaryParameter a b q N
  have hB : B ≠ 0 :=
    auxiliaryParameter_ne_zero a b q hsource hq0 N
  have hzeroDen :
      Heine.DenominatorAdmissible (0 * (a * q ^ 2)) (q ^ 2) := by
    intro n
    simp [Entry_1_3_2.finiteQPoch_zero_parameter]
  have htransform :=
    Heine.transformation_crossMultiplied
      0 B (b * q) q (a * q ^ 2)
      hsource.1
      (norm_auxiliaryParameter_lt_one a b q hsource N)
      hB
      (norm_aq2_lt_one a b q hsource)
      (bq_denominatorAdmissible a b q hsource)
      hzeroDen
  rw [heine_leftSeries_eq_deformedLeftSeries a b q B,
    heine_rightSeries_eq_deformedRightSeries a b q B hB]
    at htransform
  simpa [B, qPochhammerInfinity, qPochhammerFactor,
    mul_assoc] using htransform

/-- The auxiliary infinite product tends to one as `B_N → 0`. -/
theorem tendsto_auxiliaryProduct_one (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Tendsto
      (fun N : ℕ =>
        qPochhammerInfinity (auxiliaryParameter a b q N) q)
      atTop (𝓝 1) := by
  simpa [auxiliaryParameter] using
    tendsto_qPochhammerInfinity_parameter_qpow
      (auxiliaryScale a b q) q hsource.1

/--
The denominator-cleared source identity follows on the nonzero-base locus by
taking limits in the pointwise Heine identities.
-/
theorem crossMultiplied_of_q_ne_zero (a b q : ℂ)
    (hsource : sourceDomain a b q) (hq0 : q ≠ 0) :
    crossMultipliedStatement a b q := by
  have hequality :
      ∀ N : ℕ,
        qPochhammerInfinity (b * q) q *
            qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
            deformedLeftSeries a b q
              (auxiliaryParameter a b q N) =
          qPochhammerInfinity (auxiliaryParameter a b q N) q *
            deformedRightSeries a b q
              (auxiliaryParameter a b q N) :=
    heine_deformed_identity a b q hsource hq0
  have hleft :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity (b * q) q *
            qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
            deformedLeftSeries a b q
              (auxiliaryParameter a b q N))
        atTop
        (𝓝
          (qPochhammerInfinity (b * q) q *
            qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
            leftSeries a b q)) :=
    (tendsto_const_nhds.mul_const
      (qPochhammerInfinity (a * q ^ 2) (q ^ 2))).mul
        (tendsto_deformedLeftSeries a b q hsource)
  have hright :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity (auxiliaryParameter a b q N) q *
            deformedRightSeries a b q
              (auxiliaryParameter a b q N))
        atTop (𝓝 (rightSeries a b q)) := by
    simpa using
      (tendsto_auxiliaryProduct_one a b q hsource).mul
        (tendsto_deformedRightSeries a b q hsource)
  have hlimit :=
    tendsto_nhds_unique
      (hleft.congr' (Eventually.of_forall hequality)) hright
  rw [crossMultipliedStatement]
  simpa [mul_assoc, mul_comm, mul_left_comm] using hlimit

/-! ## Absolute convergence and the zero-base endpoint -/

/-- The source-left series is absolutely summable. -/
theorem leftSeries_summable (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Summable (leftTerm a b q) := by
  obtain ⟨C, hC⟩ :=
    exists_leftDenominatorCoefficient_norm_bound a b q hsource
  have hbound :
      Summable (fun n : ℕ => C * ‖a * q ^ 2‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg (a * q ^ 2))
      (norm_aq2_lt_one a b q hsource)).mul_left C
  refine hbound.of_norm_bounded ?_
  intro n
  rw [leftTerm_eq, norm_mul, norm_pow]
  calc
    ‖a * q ^ 2‖ ^ n * ‖leftDenominatorCoefficient b q n‖ ≤
        ‖a * q ^ 2‖ ^ n * C :=
      mul_le_mul_of_nonneg_left (hC n)
        (pow_nonneg (norm_nonneg (a * q ^ 2)) n)
    _ = C * ‖a * q ^ 2‖ ^ n := by ring

/-- The zero-parameter polynomial has norm at most `‖b‖^n`. -/
theorem norm_scaledParameterPoch_zero_le
    (b q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ‖scaledParameterPoch b q 0 n‖ ≤ ‖b‖ ^ n := by
  rw [scaledParameterPoch_zero, norm_mul, norm_mul, norm_pow,
    norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hqpow :
      ‖q‖ ^ RNotesQseries.triangular n ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  simpa using
    mul_le_mul_of_nonneg_left hqpow
      (pow_nonneg (norm_nonneg b) n)

/-- The source-right series is absolutely summable. -/
theorem rightSeries_summable (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Summable (rightTerm a b q) := by
  obtain ⟨C, hC⟩ :=
    exists_rightCoefficient_norm_bound a b q hsource
  have hbound :
      Summable (fun n : ℕ => C * ‖b‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg b)
      hsource.2.2).mul_left C
  refine hbound.of_norm_bounded ?_
  intro n
  rw [rightTerm_eq, norm_mul]
  calc
    ‖scaledParameterPoch b q 0 n‖ * ‖rightCoefficient a q n‖ ≤
        ‖b‖ ^ n * C :=
      mul_le_mul
        (norm_scaledParameterPoch_zero_le b q hsource.1 n)
        (hC n) (norm_nonneg _)
        (pow_nonneg (norm_nonneg b) n)
    _ = C * ‖b‖ ^ n := by ring

/-- Every positive-index left summand vanishes at `q=0`. -/
theorem leftTerm_q_zero_succ (a b : ℂ) (n : ℕ) :
    leftTerm a b 0 (n + 1) = 0 := by
  simp [leftTerm]

/-- Every positive-index right summand vanishes at `q=0`. -/
theorem rightTerm_q_zero_succ (a b : ℂ) (n : ℕ) :
    rightTerm a b 0 (n + 1) = 0 := by
  have htri :
      RNotesQseries.triangular (n + 1) ≠ 0 := by
    rw [RNotesQseries.triangular_succ]
    omega
  simp [rightTerm, htri]

/-- The left series has value one at zero base. -/
@[simp] theorem leftSeries_q_zero (a b : ℂ) :
    leftSeries a b 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_q_zero_succ a b n

/-- The right series has value one at zero base. -/
@[simp] theorem rightSeries_q_zero (a b : ℂ) :
    rightSeries a b 0 = 1 := by
  rw [rightSeries, tsum_eq_single 0]
  · simp [rightTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact rightTerm_q_zero_succ a b n

/-- Entry 1.4.4 holds directly at zero base. -/
theorem crossMultiplied_q_zero (a b : ℂ) :
    crossMultipliedStatement a b 0 := by
  simp [crossMultipliedStatement, qPochhammerInfinity,
    qPochhammerFactor]

/-! ## Source relation and capstone theorems -/

/--
The two controlled series limits and their pointwise Heine equality record
the source proof's exact specialization and limiting operation.
-/
theorem relationToHeineLimit (a b q : ℂ)
    (hsource : sourceDomain a b q) (hq0 : q ≠ 0) :
    Tendsto
        (fun N : ℕ =>
          deformedLeftSeries a b q (auxiliaryParameter a b q N))
        atTop (𝓝 (leftSeries a b q)) ∧
      Tendsto
        (fun N : ℕ =>
          deformedRightSeries a b q (auxiliaryParameter a b q N))
        atTop (𝓝 (rightSeries a b q)) ∧
      ∀ N : ℕ,
        qPochhammerInfinity (b * q) q *
            qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
            deformedLeftSeries a b q
              (auxiliaryParameter a b q N) =
          qPochhammerInfinity (auxiliaryParameter a b q N) q *
            deformedRightSeries a b q
              (auxiliaryParameter a b q N) :=
  ⟨tendsto_deformedLeftSeries a b q hsource,
    tendsto_deformedRightSeries a b q hsource,
    heine_deformed_identity a b q hsource hq0⟩

/-- Entry 1.4.4 in denominator-cleared form on the printed domain. -/
theorem crossMultiplied (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    crossMultipliedStatement a b q := by
  by_cases hq0 : q = 0
  · subst q
    exact crossMultiplied_q_zero a b
  · exact crossMultiplied_of_q_ne_zero a b q hsource hq0

/-- Both infinite products in the printed denominator are nonzero. -/
theorem sourceProducts_ne_zero (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    qPochhammerInfinity (a * q ^ 2) (q ^ 2) ≠ 0 ∧
      qPochhammerInfinity (b * q) q ≠ 0 := by
  constructor
  · exact qPochhammerInfinity_ne_zero_of_norm_lt_one
      (a * q ^ 2) (q ^ 2) (norm_aq2_lt_one a b q hsource)
      (norm_q_sq_lt_one a b q hsource)
  · exact qPochhammerInfinity_ne_zero_of_norm_lt_one
      (b * q) q (norm_bq_lt_one a b q hsource) hsource.1

/-- The quotient identity exactly as printed in Entry 1.4.4. -/
theorem regularLocus (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    regularLocusStatement a b q := by
  have hproducts := sourceProducts_ne_zero a b q hsource
  have hcross := crossMultiplied a b q hsource
  rw [crossMultipliedStatement] at hcross
  rw [regularLocusStatement]
  apply (eq_div_iff (mul_ne_zero hproducts.1 hproducts.2)).mpr
  simpa [mul_assoc, mul_comm, mul_left_comm] using hcross

end RNotes.PartII.Chapter01.Entry_1_4_4


