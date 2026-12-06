-- Prove2me | Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
-- name    : RNotes_PartII_Chapter01_Entry_1_4_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:29:27.390484+00:00
-- url     : https://prove2.me/theorems/374b7cb9-5c0e-5ba3-b63f-adcf38a78139
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_4_3
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_4_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 80 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_4_3 of the rnote repository at 163a232e.

import Definitions.hex_3b.hex_fe.Def_RNotes_PartII_Chapter01_Entry_1_4_2
import Definitions.hex_8e.hex_3e.Def_RNotes_PartII_Chapter01_Entry_1_3_2

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.3

The source sets `h = 2`, `C = 0`, and `t = τ` in Theorem 1.2.1, replaces
`A` by `b*q/τ` and `B` by `a*q`, and lets `τ → 0`.

This file carries out that limit along an explicit nonzero geometric sequence.
Both transformed series are handled by dominated convergence.  The cases
`q = 0` and `a = 0`, where the internal Heine parameter `B` vanishes, are
then closed directly and by continuity, respectively.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_3

open RNotes
open Filter
open scoped Topology

/-- The chapter convention and the two printed local norm conditions. -/
def sourceDomain (a b q : ℂ) : Prop :=
  ‖q‖ < 1 ∧ ‖a * q‖ < 1 ∧ ‖b‖ < 1

/-- The summand on the left side of Entry 1.4.3. -/
noncomputable def leftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (a * q) ^ n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch (b * q) (q ^ 2) n)

/-- The series on the left side of Entry 1.4.3. -/
noncomputable def leftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a b q n

/-- The summand in the numerator series on the right of Entry 1.4.3. -/
noncomputable def rightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n *
      RNotes.Upstream.finiteQPoch (a * q) q (2 * n) *
      b ^ n * q ^ (n ^ 2) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The numerator series on the right side of Entry 1.4.3. -/
noncomputable def rightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm a b q n

/-- The denominator-cleared form of the source identity. -/
noncomputable def crossMultipliedStatement (a b q : ℂ) : Prop :=
  qPochhammerInfinity (a * q) q *
      qPochhammerInfinity (b * q) (q ^ 2) *
      leftSeries a b q =
    rightSeries a b q

/-- The quotient identity exactly as printed. -/
noncomputable def regularLocusStatement (a b q : ℂ) : Prop :=
  leftSeries a b q =
    rightSeries a b q /
      (qPochhammerInfinity (a * q) q *
        qPochhammerInfinity (b * q) (q ^ 2))

/-! ## Basic analytic consequences -/

/-- The printed bounds imply `‖b*q‖ < 1`. -/
theorem norm_bq_lt_one (a b q : ℂ) (hsource : sourceDomain a b q) :
    ‖b * q‖ < 1 := by
  rw [norm_mul]
  calc
    ‖b‖ * ‖q‖ ≤ ‖b‖ * 1 :=
      mul_le_mul_of_nonneg_left hsource.1.le (norm_nonneg b)
    _ = ‖b‖ := by ring
    _ < 1 := hsource.2.2

/-- Squaring the base preserves its open-unit-disk condition. -/
theorem norm_q_sq_lt_one (a b q : ℂ) (hsource : sourceDomain a b q) :
    ‖q ^ 2‖ < 1 :=
  Heine.norm_sq_lt_one q hsource.1

/-- Every finite `(b*q;q²)_n` denominator is nonzero on the source domain. -/
theorem bq_denominatorAdmissible (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Heine.DenominatorAdmissible (b * q) (q ^ 2) := by
  intro n
  apply finiteQPoch_ne_zero_of_factors
  intro k
  rw [qPochhammerFactor]
  apply sub_ne_zero.mpr
  intro hfactor
  have hnorm :
      ‖b * q‖ * ‖q ^ 2‖ ^ k = 1 := by
    rw [← norm_pow, ← norm_mul, ← hfactor]
    simp
  have hpow : ‖q ^ 2‖ ^ k ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2))
      (norm_q_sq_lt_one a b q hsource).le
  have hlt : ‖b * q‖ * ‖q ^ 2‖ ^ k < 1 := by
    calc
      _ ≤ ‖b * q‖ * 1 :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg (b * q))
      _ = ‖b * q‖ := by ring
      _ < 1 := norm_bq_lt_one a b q hsource
  exact (ne_of_lt hlt) hnorm

/-! ## The polynomial Heine deformation -/

/--
The singular-looking factor `(b*q/τ;q²)_n τ^n` in polynomial form.
-/
noncomputable def scaledParameterPoch
    (b q τ : ℂ) (n : ℕ) : ℂ :=
  Entry_1_3_2.scaledFinitePoch τ (-b * q) (q ^ 2) n

/-- The series on the left of Heine before `τ → 0`. -/
noncomputable def deformedRightTerm
    (a b q τ : ℂ) (n : ℕ) : ℂ :=
  scaledParameterPoch b q τ n *
      RNotes.Upstream.finiteQPoch (a * q) q (2 * n) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The corresponding deformed series. -/
noncomputable def deformedRightSeries (a b q τ : ℂ) : ℂ :=
  ∑' n : ℕ, deformedRightTerm a b q τ n

/-- The transformed Heine series before `τ → 0`. -/
noncomputable def deformedLeftTerm
    (a b q τ : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch τ (q ^ 2) n *
      (a * q) ^ n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch (b * q) (q ^ 2) n)

/-- The corresponding deformed series. -/
noncomputable def deformedLeftSeries (a b q τ : ℂ) : ℂ :=
  ∑' n : ℕ, deformedLeftTerm a b q τ n

/--
Away from `τ = 0`, the scaled polynomial is the finite factor appearing in
the specialized Heine summand.
-/
theorem finitePoch_mul_pow_eq_scaledParameterPoch
    (b q τ : ℂ) (hτ : τ ≠ 0) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (b * q / τ) (q ^ 2) n * τ ^ n =
      scaledParameterPoch b q τ n := by
  have h :=
    Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
      τ (-b * q) (q ^ 2) hτ n
  simpa [scaledParameterPoch] using h

/--
At `τ = 0`, the scaled polynomial is
`(-1)^n b^n q^(n^2)`.
-/
theorem scaledParameterPoch_zero (b q : ℂ) (n : ℕ) :
    scaledParameterPoch b q 0 n =
      (-1 : ℂ) ^ n * b ^ n * q ^ (n ^ 2) := by
  induction n with
  | zero =>
      simp [scaledParameterPoch, Entry_1_3_2.scaledFinitePoch]
  | succ n ih =>
      rw [scaledParameterPoch,
        Entry_1_3_2.scaledFinitePoch_succ]
      change
        scaledParameterPoch b q 0 n *
            (0 + -b * q * (q ^ 2) ^ n) =
          (-1 : ℂ) ^ (n + 1) * b ^ (n + 1) * q ^ (n + 1) ^ 2
      rw [ih]
      have hsquare : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      rw [hsquare, pow_add, pow_add, pow_one]
      simp only [zero_add, pow_one]
      rw [show (q ^ 2) ^ n = q ^ (2 * n) by rw [← pow_mul]]
      ring

/-- The left Heine term is the polynomially deformed right term. -/
theorem heine_leftTerm_eq_deformedRightTerm
    (a b q τ : ℂ) (hτ : τ ≠ 0) (n : ℕ) :
    Heine.leftTerm (b * q / τ) (a * q) 0 q τ n =
      deformedRightTerm a b q τ n := by
  unfold Heine.leftTerm deformedRightTerm
  rw [Entry_1_3_2.finiteQPoch_zero_parameter]
  simp only [mul_one]
  have hscaled :=
    finitePoch_mul_pow_eq_scaledParameterPoch b q τ hτ n
  calc
    RNotes.Upstream.finiteQPoch (b * q / τ) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (a * q) q (2 * n) /
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          τ ^ n =
        (RNotes.Upstream.finiteQPoch (b * q / τ) (q ^ 2) n *
            τ ^ n) *
          RNotes.Upstream.finiteQPoch (a * q) q (2 * n) /
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by ring
    _ = scaledParameterPoch b q τ n *
          RNotes.Upstream.finiteQPoch (a * q) q (2 * n) /
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
      rw [hscaled]

/-- The transformed Heine term is the deformed source-left term. -/
theorem heine_rightTerm_eq_deformedLeftTerm
    (a b q τ : ℂ) (hτ : τ ≠ 0) (n : ℕ) :
    Heine.rightTerm (b * q / τ) (a * q) 0 q τ n =
      deformedLeftTerm a b q τ n := by
  have hproduct : (b * q / τ) * τ = b * q := by
    field_simp [hτ]
  unfold Heine.rightTerm deformedLeftTerm
  rw [hproduct]
  simp [Entry_1_3_2.finiteQPoch_zero_parameter]
  ring

/-- The whole left Heine series is the deformed right series. -/
theorem heine_leftSeries_eq_deformedRightSeries
    (a b q τ : ℂ) (hτ : τ ≠ 0) :
    Heine.leftSeries (b * q / τ) (a * q) 0 q τ =
      deformedRightSeries a b q τ := by
  apply tsum_congr
  exact heine_leftTerm_eq_deformedRightTerm a b q τ hτ

/-- The whole transformed Heine series is the deformed source-left series. -/
theorem heine_rightSeries_eq_deformedLeftSeries
    (a b q τ : ℂ) (hτ : τ ≠ 0) :
    Heine.rightSeries (b * q / τ) (a * q) 0 q τ =
      deformedLeftSeries a b q τ := by
  apply tsum_congr
  exact heine_rightTerm_eq_deformedLeftTerm a b q τ hτ

/-! ## Uniform coefficient bounds -/

/-- A convergent finite q-Pochhammer sequence is uniformly norm-bounded. -/
theorem exists_finiteQPoch_norm_bound (c Q : ℂ) (hQ : ‖Q‖ < 1) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖RNotes.Upstream.finiteQPoch c Q n‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto
      (RNotes.Upstream.finiteQPoch c Q)
      (tendsto_finiteQPoch_atTop c Q hQ)).exists_norm_le
  exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩

/--
If the limiting infinite product is nonzero, the inverses of all finite
q-Pochhammer prefixes are uniformly norm-bounded.
-/
theorem exists_finiteQPoch_inv_norm_bound
    (c Q : ℂ) (hQ : ‖Q‖ < 1)
    (hinf : qPochhammerInfinity c Q ≠ 0) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖(RNotes.Upstream.finiteQPoch c Q n)⁻¹‖ ≤ C := by
  have ht :
      Tendsto
        (fun n : ℕ => (RNotes.Upstream.finiteQPoch c Q n)⁻¹)
        atTop (𝓝 (qPochhammerInfinity c Q)⁻¹) :=
    (tendsto_finiteQPoch_atTop c Q hQ).inv₀ hinf
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
  exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩

/-- The coefficient multiplying the scaled polynomial in the right series. -/
noncomputable def rightCoefficient (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (a * q) q (2 * n) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The inverse finite denominator coefficient in the left series. -/
noncomputable def leftDenominatorCoefficient (b q : ℂ) (n : ℕ) : ℂ :=
  (RNotes.Upstream.finiteQPoch q q n *
    RNotes.Upstream.finiteQPoch (b * q) (q ^ 2) n)⁻¹

/-- The right-series coefficients are uniformly bounded. -/
theorem exists_rightCoefficient_norm_bound
    (a b q : ℂ) (hsource : sourceDomain a b q) :
    ∃ C : ℝ, ∀ n : ℕ, ‖rightCoefficient a q n‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ :=
    exists_finiteQPoch_norm_bound (a * q) q hsource.1
  have hq2 := norm_q_sq_lt_one a b q hsource
  have hq2inf :
      qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q ^ 2) (q ^ 2) hq2 hq2
  obtain ⟨C₂, hC₂⟩ :=
    exists_finiteQPoch_inv_norm_bound (q ^ 2) (q ^ 2) hq2 hq2inf
  have hC₁_nonneg : 0 ≤ C₁ :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (a * q) q 0)).trans (hC₁ 0)
  refine ⟨C₁ * C₂, fun n => ?_⟩
  rw [rightCoefficient, div_eq_mul_inv, norm_mul]
  exact mul_le_mul (hC₁ (2 * n)) (hC₂ n)
    (norm_nonneg _) hC₁_nonneg

/-- The left-series inverse denominator coefficients are uniformly bounded. -/
theorem exists_leftDenominatorCoefficient_norm_bound
    (a b q : ℂ) (hsource : sourceDomain a b q) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖leftDenominatorCoefficient b q n‖ ≤ C := by
  have hq2 := norm_q_sq_lt_one a b q hsource
  have heulerInf := eulerPochhammerInfinity_ne_zero q hsource.1
  have hbqInf :
      qPochhammerInfinity (b * q) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (b * q) (q ^ 2) (norm_bq_lt_one a b q hsource) hq2
  have ht :
      Tendsto (leftDenominatorCoefficient b q) atTop
        (𝓝
          (qPochhammerInfinity q q *
            qPochhammerInfinity (b * q) (q ^ 2))⁻¹) := by
    apply
      ((tendsto_finiteQPoch_atTop q q hsource.1).mul
        (tendsto_finiteQPoch_atTop (b * q) (q ^ 2) hq2)).inv₀
    exact mul_ne_zero heulerInf hbqInf
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto
      (leftDenominatorCoefficient b q) ht).exists_norm_le
  exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩

/-! ## A uniformly small nonzero auxiliary parameter -/

/--
A real radius small enough for both geometric majorants used in the Heine
limit.
-/
noncomputable def auxiliaryRadius (a b q : ℂ) : ℝ :=
  (1 - max ‖a * q‖ ‖b * q‖) / 2

/-- The positive real radius, regarded as a complex number. -/
noncomputable def auxiliaryScale (a b q : ℂ) : ℂ :=
  (auxiliaryRadius a b q : ℝ)

/-- The nonzero geometric sequence along which the Heine parameter tends to zero. -/
noncomputable def auxiliaryParameter (a b q : ℂ) (N : ℕ) : ℂ :=
  auxiliaryScale a b q * (q ^ 2) ^ N

/-- The maximum of the two relevant source norms is below one. -/
theorem max_source_norm_lt_one (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    max ‖a * q‖ ‖b * q‖ < 1 :=
  max_lt hsource.2.1 (norm_bq_lt_one a b q hsource)

/-- The auxiliary radius is positive. -/
theorem auxiliaryRadius_pos (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    0 < auxiliaryRadius a b q := by
  rw [auxiliaryRadius]
  linarith [max_source_norm_lt_one a b q hsource]

/-- The auxiliary radius is below one. -/
theorem auxiliaryRadius_lt_one (a b q : ℂ)
    (_hsource : sourceDomain a b q) :
    auxiliaryRadius a b q < 1 := by
  have hmax_nonneg :
      0 ≤ max ‖a * q‖ ‖b * q‖ :=
    le_max_of_le_left (norm_nonneg (a * q))
  rw [auxiliaryRadius]
  linarith

/-- The scaled-polynomial geometric ratio is below one. -/
theorem auxiliaryRadius_add_norm_bq_lt_one (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    auxiliaryRadius a b q + ‖b * q‖ < 1 := by
  have hbq_le :
      ‖b * q‖ ≤ max ‖a * q‖ ‖b * q‖ :=
    le_max_right _ _
  rw [auxiliaryRadius]
  linarith [max_source_norm_lt_one a b q hsource]

/-- The deformed source-left geometric ratio is below one. -/
theorem one_add_auxiliaryRadius_mul_norm_aq_lt_one
    (a b q : ℂ) (hsource : sourceDomain a b q) :
    (1 + auxiliaryRadius a b q) * ‖a * q‖ < 1 := by
  let M : ℝ := max ‖a * q‖ ‖b * q‖
  have hM0 : 0 ≤ M := by
    dsimp [M]
    exact le_max_of_le_left (norm_nonneg (a * q))
  have hM1 : M < 1 := by
    exact max_source_norm_lt_one a b q hsource
  have haq_le : ‖a * q‖ ≤ M := by
    exact le_max_left _ _
  have hrho_nonneg : 0 ≤ auxiliaryRadius a b q :=
    (auxiliaryRadius_pos a b q hsource).le
  have hfactor_nonneg : 0 ≤ 1 + auxiliaryRadius a b q := by positivity
  have hle :
      (1 + auxiliaryRadius a b q) * ‖a * q‖ ≤
        (1 + auxiliaryRadius a b q) * M :=
    mul_le_mul_of_nonneg_left haq_le hfactor_nonneg
  have hpositive : 0 < (1 - M) * (2 - M) :=
    mul_pos (sub_pos.mpr hM1) (by linarith)
  have hrho : auxiliaryRadius a b q = (1 - M) / 2 := by
    rfl
  rw [hrho] at hle ⊢
  nlinarith

/-- The auxiliary complex scale has norm equal to its radius. -/
theorem norm_auxiliaryScale (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    ‖auxiliaryScale a b q‖ = auxiliaryRadius a b q := by
  rw [auxiliaryScale, Complex.norm_real, Real.norm_of_nonneg]
  exact (auxiliaryRadius_pos a b q hsource).le

/-- Every auxiliary parameter has norm at most the chosen radius. -/
theorem norm_auxiliaryParameter_le (a b q : ℂ)
    (hsource : sourceDomain a b q) (N : ℕ) :
    ‖auxiliaryParameter a b q N‖ ≤ auxiliaryRadius a b q := by
  rw [auxiliaryParameter, norm_mul, norm_pow,
    norm_auxiliaryScale a b q hsource]
  have hpow :
      ‖q ^ 2‖ ^ N ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2))
      (norm_q_sq_lt_one a b q hsource).le
  simpa using
    mul_le_mul_of_nonneg_left hpow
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
  · exact pow_ne_zero N (pow_ne_zero 2 hq0)

/-- The auxiliary parameters tend to zero. -/
theorem tendsto_auxiliaryParameter_zero (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Tendsto (auxiliaryParameter a b q) atTop (𝓝 0) := by
  have ht :
      Tendsto
        (fun N : ℕ =>
          auxiliaryScale a b q * (q ^ 2) ^ N)
        atTop (𝓝 (auxiliaryScale a b q * 0)) :=
    tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (norm_q_sq_lt_one a b q hsource))
  first | exact ht | (have hsimpa_aux := ht; simp [auxiliaryParameter] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := ht; simp [auxiliaryParameter] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [auxiliaryParameter] using ht

/-! ## Dominated convergence for the two deformed series -/

/-- The polynomial deformation converges pointwise to its `τ=0` value. -/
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
      (-b * q * (q ^ 2) ^ k) using 1 <;> (try rfl)

/-- The finite factor `(τ;q²)_n` converges pointwise to one. -/
theorem tendsto_finite_auxiliaryPoch (a b q : ℂ)
    (hsource : sourceDomain a b q) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        RNotes.Upstream.finiteQPoch
          (auxiliaryParameter a b q N) (q ^ 2) n)
      atTop (𝓝 1) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [show (1 : ℂ) = 1 * 1 by ring]
      apply ih.mul
      have ht :=
        (tendsto_auxiliaryParameter_zero a b q hsource).mul_const
          ((q ^ 2) ^ n)
      simpa using tendsto_const_nhds.sub ht

/-- The deformed right term is a scaled polynomial times a fixed coefficient. -/
theorem deformedRightTerm_eq
    (a b q τ : ℂ) (n : ℕ) :
    deformedRightTerm a b q τ n =
      scaledParameterPoch b q τ n * rightCoefficient a q n := by
  unfold deformedRightTerm rightCoefficient
  ring

/-- The source right term is the `τ=0` scaled polynomial times that coefficient. -/
theorem rightTerm_eq (a b q : ℂ) (n : ℕ) :
    rightTerm a b q n =
      scaledParameterPoch b q 0 n * rightCoefficient a q n := by
  rw [scaledParameterPoch_zero]
  unfold rightTerm rightCoefficient
  ring

/-- The deformed left term is its finite factor times a fixed coefficient. -/
theorem deformedLeftTerm_eq
    (a b q τ : ℂ) (n : ℕ) :
    deformedLeftTerm a b q τ n =
      RNotes.Upstream.finiteQPoch τ (q ^ 2) n *
        ((a * q) ^ n * leftDenominatorCoefficient b q n) := by
  unfold deformedLeftTerm leftDenominatorCoefficient
  rw [div_eq_mul_inv]
  ring

/-- The source left term is the same fixed coefficient. -/
theorem leftTerm_eq (a b q : ℂ) (n : ℕ) :
    leftTerm a b q n =
      (a * q) ^ n * leftDenominatorCoefficient b q n := by
  unfold leftTerm leftDenominatorCoefficient
  rw [div_eq_mul_inv]

/-- The deformed right terms converge pointwise to the source right terms. -/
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

/-- The deformed left terms converge pointwise to the source left terms. -/
theorem tendsto_deformedLeftTerm (a b q : ℂ)
    (hsource : sourceDomain a b q) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        deformedLeftTerm a b q (auxiliaryParameter a b q N) n)
      atTop (𝓝 (leftTerm a b q n)) := by
  rw [leftTerm_eq]
  simpa [deformedLeftTerm_eq] using
    (tendsto_finite_auxiliaryPoch a b q hsource n).mul_const
      ((a * q) ^ n * leftDenominatorCoefficient b q n)

/-- Uniform geometric bound for the scaled polynomial. -/
theorem norm_scaledParameterPoch_auxiliary_le
    (a b q : ℂ) (hsource : sourceDomain a b q)
    (N n : ℕ) :
    ‖scaledParameterPoch b q (auxiliaryParameter a b q N) n‖ ≤
      (auxiliaryRadius a b q + ‖b * q‖) ^ n := by
  have hbase := norm_q_sq_lt_one a b q hsource
  have hbound :=
    Entry_1_3_2.norm_scaledFinitePoch_le_general
      (auxiliaryParameter a b q N) (-b * q) (q ^ 2) hbase n
  change
    ‖Entry_1_3_2.scaledFinitePoch
        (auxiliaryParameter a b q N) (-b * q) (q ^ 2) n‖ ≤
      (auxiliaryRadius a b q + ‖b * q‖) ^ n
  have hbound' :
      ‖Entry_1_3_2.scaledFinitePoch
          (auxiliaryParameter a b q N) (-b * q) (q ^ 2) n‖ ≤
        (‖auxiliaryParameter a b q N‖ + ‖b * q‖) ^ n := by
    simpa [norm_mul] using hbound
  exact hbound'.trans
    (pow_le_pow_left₀
      (by positivity : 0 ≤ ‖auxiliaryParameter a b q N‖ + ‖b * q‖)
      (by
        linarith [norm_auxiliaryParameter_le a b q hsource N]) n)

/-- Uniform exponential bound for `(τ;q²)_n`. -/
theorem norm_finite_auxiliaryPoch_le
    (a b q : ℂ) (hsource : sourceDomain a b q)
    (N n : ℕ) :
    ‖RNotes.Upstream.finiteQPoch
        (auxiliaryParameter a b q N) (q ^ 2) n‖ ≤
      (1 + auxiliaryRadius a b q) ^ n := by
  have hscaled :=
    Entry_1_3_2.norm_scaledFinitePoch_le_general
      1 (-auxiliaryParameter a b q N) (q ^ 2)
      (norm_q_sq_lt_one a b q hsource) n
  have heq :
      RNotes.Upstream.finiteQPoch
          (auxiliaryParameter a b q N) (q ^ 2) n =
        Entry_1_3_2.scaledFinitePoch
          1 (-auxiliaryParameter a b q N) (q ^ 2) n := by
    simpa using
      Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
        1 (-auxiliaryParameter a b q N) (q ^ 2)
        (one_ne_zero : (1 : ℂ) ≠ 0) n
  rw [heq]
  rw [norm_neg, norm_one] at hscaled
  exact hscaled.trans
    (pow_le_pow_left₀
      (by positivity : 0 ≤ 1 + ‖auxiliaryParameter a b q N‖)
      (by
        linarith [norm_auxiliaryParameter_le a b q hsource N]) n)

/-- Tannery's theorem for the polynomially deformed right series. -/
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
  have hr1 : r < 1 := by
    exact auxiliaryRadius_add_norm_bq_lt_one a b q hsource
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
    tendsto_tsum_of_dominated_convergence
      hbound (tendsto_deformedRightTerm a b q hsource) hdominated
  simpa [deformedRightSeries, rightSeries] using ht

/-- Tannery's theorem for the deformed source-left series. -/
theorem tendsto_deformedLeftSeries (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Tendsto
      (fun N : ℕ =>
        deformedLeftSeries a b q (auxiliaryParameter a b q N))
      atTop (𝓝 (leftSeries a b q)) := by
  obtain ⟨C, hC⟩ :=
    exists_leftDenominatorCoefficient_norm_bound a b q hsource
  let r : ℝ := (1 + auxiliaryRadius a b q) * ‖a * q‖
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact mul_nonneg
      (add_nonneg zero_le_one (auxiliaryRadius_pos a b q hsource).le)
      (norm_nonneg (a * q))
  have hr1 : r < 1 :=
    one_add_auxiliaryRadius_mul_norm_aq_lt_one a b q hsource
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
      _ ≤ (1 + auxiliaryRadius a b q) ^ n *
            (‖a * q‖ ^ n * C) :=
        mul_le_mul
          (norm_finite_auxiliaryPoch_le a b q hsource N n)
          (mul_le_mul_of_nonneg_left (hC n)
            (pow_nonneg (norm_nonneg (a * q)) n))
          (mul_nonneg (pow_nonneg (norm_nonneg (a * q)) n)
            (norm_nonneg (leftDenominatorCoefficient b q n)))
          (pow_nonneg
            (add_nonneg zero_le_one
              (auxiliaryRadius_pos a b q hsource).le) n)
      _ = C * r ^ n := by
        dsimp [r]
        rw [mul_pow]
        ring
  have ht :=
    tendsto_tsum_of_dominated_convergence
      hbound (tendsto_deformedLeftTerm a b q hsource) hdominated
  simpa [deformedLeftSeries, leftSeries] using ht

/-! ## Heine specialization and the nondegenerate limit -/

/--
For each nonzero auxiliary parameter, the Heine transformation is exactly
the equality between the two deformed source series.
-/
theorem heine_deformed_identity (a b q : ℂ)
    (hsource : sourceDomain a b q)
    (haq : a * q ≠ 0) (hq0 : q ≠ 0) (N : ℕ) :
    qPochhammerInfinity (auxiliaryParameter a b q N) (q ^ 2) *
        deformedRightSeries a b q (auxiliaryParameter a b q N) =
      qPochhammerInfinity (a * q) q *
        qPochhammerInfinity (b * q) (q ^ 2) *
        deformedLeftSeries a b q (auxiliaryParameter a b q N) := by
  let τ := auxiliaryParameter a b q N
  have hτ : τ ≠ 0 :=
    auxiliaryParameter_ne_zero a b q hsource hq0 N
  have hproduct : (b * q / τ) * τ = b * q := by
    field_simp [hτ]
  have hzeroDen : Heine.DenominatorAdmissible 0 q := by
    intro n
    simp [Entry_1_3_2.finiteQPoch_zero_parameter]
  have htransform :=
    Heine.transformation_crossMultiplied
      (b * q / τ) (a * q) 0 q τ
      hsource.1 hsource.2.1 haq
      (norm_auxiliaryParameter_lt_one a b q hsource N)
      hzeroDen
      (by simpa [hproduct] using bq_denominatorAdmissible a b q hsource)
  rw [hproduct] at htransform
  rw [heine_leftSeries_eq_deformedRightSeries a b q τ hτ,
    heine_rightSeries_eq_deformedLeftSeries a b q τ hτ]
    at htransform
  have hzeroProduct : qPochhammerInfinity 0 q = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]
  rw [hzeroProduct, one_mul] at htransform
  simpa [τ, mul_assoc] using htransform

/-- The auxiliary infinite product tends to one. -/
theorem tendsto_auxiliaryProduct_one (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Tendsto
      (fun N : ℕ =>
        qPochhammerInfinity (auxiliaryParameter a b q N) (q ^ 2))
      atTop (𝓝 1) := by
  simpa [auxiliaryParameter] using
    tendsto_qPochhammerInfinity_parameter_qpow
      (auxiliaryScale a b q) (q ^ 2)
      (norm_q_sq_lt_one a b q hsource)

/--
The denominator-cleared source identity when both internal Heine parameters
`a*q` and `q` are nonzero.
-/
theorem crossMultiplied_of_ne_zero (a b q : ℂ)
    (hsource : sourceDomain a b q)
    (haq : a * q ≠ 0) (hq0 : q ≠ 0) :
    crossMultipliedStatement a b q := by
  have hequality :
      ∀ N : ℕ,
        qPochhammerInfinity (auxiliaryParameter a b q N) (q ^ 2) *
            deformedRightSeries a b q (auxiliaryParameter a b q N) =
          qPochhammerInfinity (a * q) q *
            qPochhammerInfinity (b * q) (q ^ 2) *
            deformedLeftSeries a b q
              (auxiliaryParameter a b q N) :=
    heine_deformed_identity a b q hsource haq hq0
  have hleft :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity (auxiliaryParameter a b q N) (q ^ 2) *
            deformedRightSeries a b q
              (auxiliaryParameter a b q N))
        atTop (𝓝 (rightSeries a b q)) := by
    simpa using
      (tendsto_auxiliaryProduct_one a b q hsource).mul
        (tendsto_deformedRightSeries a b q hsource)
  have hright :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity (a * q) q *
            qPochhammerInfinity (b * q) (q ^ 2) *
            deformedLeftSeries a b q
              (auxiliaryParameter a b q N))
        atTop
        (𝓝
          (qPochhammerInfinity (a * q) q *
            qPochhammerInfinity (b * q) (q ^ 2) *
            leftSeries a b q)) :=
    (tendsto_const_nhds.mul_const
      (qPochhammerInfinity (b * q) (q ^ 2))).mul
        (tendsto_deformedLeftSeries a b q hsource)
  have hlimit :=
    tendsto_nhds_unique
      (hleft.congr' (Eventually.of_forall hequality)) hright
  rw [crossMultipliedStatement]
  exact hlimit.symm

/-! ## Absolute convergence of the source series -/

/-- The source-left series is absolutely summable. -/
theorem leftSeries_summable (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Summable (leftTerm a b q) := by
  obtain ⟨C, hC⟩ :=
    exists_leftDenominatorCoefficient_norm_bound a b q hsource
  have hbound :
      Summable (fun n : ℕ => C * ‖a * q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg (a * q))
      hsource.2.1).mul_left C
  refine hbound.of_norm_bounded ?_
  intro n
  rw [leftTerm_eq, norm_mul, norm_pow]
  calc
    ‖a * q‖ ^ n * ‖leftDenominatorCoefficient b q n‖ ≤
        ‖a * q‖ ^ n * C :=
      mul_le_mul_of_nonneg_left (hC n)
        (pow_nonneg (norm_nonneg (a * q)) n)
    _ = C * ‖a * q‖ ^ n := by ring

/--
The norm of `b^n q^(n²)` is the norm of a quadratic theta-tail term with
parameter `b*q` and base `q²`.
-/
theorem norm_b_pow_mul_q_square (b q : ℂ) (n : ℕ) :
    ‖b ^ n * q ^ (n ^ 2)‖ =
      ‖thetaNatTerm (b * q) (q ^ 2) n‖ := by
  have hchoose : 2 * Nat.choose n 2 + n = n ^ 2 := by
    induction n with
    | zero =>
        simp
    | succ n ih =>
        rw [choose_two_succ]
        calc
          2 * (Nat.choose n 2 + n) + (n + 1) =
              (2 * Nat.choose n 2 + n) + 2 * n + 1 := by ring
          _ = n ^ 2 + 2 * n + 1 := by rw [ih]
          _ = (n + 1) ^ 2 := by ring
  simp only [thetaNatTerm, norm_mul, norm_pow]
  rw [mul_pow]
  rw [show (‖q‖ ^ 2) ^ Nat.choose n 2 =
      ‖q‖ ^ (2 * Nat.choose n 2) by rw [← pow_mul]]
  rw [mul_assoc, ← pow_add, show n + 2 * Nat.choose n 2 =
    2 * Nat.choose n 2 + n by omega, hchoose]

/-- The source-right series is absolutely summable. -/
theorem rightSeries_summable (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Summable (rightTerm a b q) := by
  obtain ⟨C, hC⟩ :=
    exists_rightCoefficient_norm_bound a b q hsource
  have hbound :
      Summable
        (fun n : ℕ =>
          C * ‖thetaNatTerm (b * q) (q ^ 2) n‖) :=
    (summable_thetaNatTerm (b * q) (q ^ 2)
      (norm_q_sq_lt_one a b q hsource)).norm.mul_left C
  refine hbound.of_norm_bounded ?_
  intro n
  rw [rightTerm_eq, norm_mul, scaledParameterPoch_zero]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc
    ‖b‖ ^ n * ‖q‖ ^ (n ^ 2) * ‖rightCoefficient a q n‖ ≤
        (‖b‖ ^ n * ‖q‖ ^ (n ^ 2)) * C :=
      mul_le_mul_of_nonneg_left (hC n)
        (mul_nonneg (pow_nonneg (norm_nonneg b) n)
          (pow_nonneg (norm_nonneg q) (n ^ 2)))
    _ = C * ‖thetaNatTerm (b * q) (q ^ 2) n‖ := by
      rw [← norm_b_pow_mul_q_square b q n]
      simp only [norm_mul, norm_pow]
      ring

/-! ## The zero-base endpoint -/

/-- Every positive-index left summand vanishes at `q=0`. -/
theorem leftTerm_q_zero_succ (a b : ℂ) (n : ℕ) :
    leftTerm a b 0 (n + 1) = 0 := by
  simp [leftTerm]

/-- Every positive-index right summand vanishes at `q=0`. -/
theorem rightTerm_q_zero_succ (a b : ℂ) (n : ℕ) :
    rightTerm a b 0 (n + 1) = 0 := by
  simp [rightTerm]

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

/-- Entry 1.4.3 holds directly at zero base. -/
theorem crossMultiplied_q_zero (a b : ℂ) :
    crossMultipliedStatement a b 0 := by
  simp [crossMultipliedStatement, qPochhammerInfinity,
    qPochhammerFactor]

/-! ## Continuity at `a = 0` -/

/-- Along `a=q^N`, the product parameter `a*q` tends to zero. -/
theorem tendsto_aParameter_mul_q_zero (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => q ^ N * q) atTop (𝓝 0) := by
  have ht :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const q
  simpa using ht

/-- The approximating nonzero parameters remain in the source domain. -/
theorem sourceDomain_qpow (b q : ℂ)
    (hq : ‖q‖ < 1) (hb : ‖b‖ < 1) (N : ℕ) :
    sourceDomain (q ^ N) b q := by
  refine ⟨hq, ?_, hb⟩
  rw [norm_mul, norm_pow]
  have hqpow : ‖q‖ ^ N ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  calc
    ‖q‖ ^ N * ‖q‖ ≤ 1 * ‖q‖ :=
      mul_le_mul_of_nonneg_right hqpow (norm_nonneg q)
    _ = ‖q‖ := by ring
    _ < 1 := hq

/-- The source-left terms are continuous along `a=q^N → 0`. -/
theorem tendsto_leftTerm_a_qpow (b q : ℂ)
    (hq : ‖q‖ < 1) (n : ℕ) :
    Tendsto (fun N : ℕ => leftTerm (q ^ N) b q n)
      atTop (𝓝 (leftTerm 0 b q n)) := by
  change
    Tendsto
      (fun N : ℕ =>
        (q ^ N * q) ^ n * leftDenominatorCoefficient b q n)
      atTop
      (𝓝 ((0 * q) ^ n * leftDenominatorCoefficient b q n))
  simpa using
    (tendsto_aParameter_mul_q_zero q hq).pow n |>.mul_const
      (leftDenominatorCoefficient b q n)

/-- The source-left series is continuous along `a=q^N → 0`. -/
theorem tendsto_leftSeries_a_qpow (b q : ℂ)
    (hq : ‖q‖ < 1) (hb : ‖b‖ < 1) :
    Tendsto (fun N : ℕ => leftSeries (q ^ N) b q)
      atTop (𝓝 (leftSeries 0 b q)) := by
  have hsource0 : sourceDomain 0 b q := by
    simp [sourceDomain, hq, hb]
  obtain ⟨C, hC⟩ :=
    exists_leftDenominatorCoefficient_norm_bound 0 b q hsource0
  have hbound :
      Summable (fun n : ℕ => C * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖leftTerm (q ^ N) b q n‖ ≤ C * ‖q‖ ^ n := by
    apply Eventually.of_forall
    intro N n
    have hqpowN : ‖q‖ ^ N ≤ 1 :=
      pow_le_one₀ (norm_nonneg q) hq.le
    have hparam : ‖q ^ N * q‖ ≤ ‖q‖ := by
      rw [norm_mul, norm_pow]
      nlinarith [norm_nonneg q]
    rw [leftTerm_eq, norm_mul, norm_pow]
    calc
      ‖q ^ N * q‖ ^ n *
            ‖leftDenominatorCoefficient b q n‖ ≤
          ‖q‖ ^ n * C :=
        mul_le_mul
          (pow_le_pow_left₀ (norm_nonneg _) hparam n)
          (hC n) (norm_nonneg _)
          (pow_nonneg (norm_nonneg q) n)
      _ = C * ‖q‖ ^ n := by ring
  have ht :=
    tendsto_tsum_of_dominated_convergence hbound
      (tendsto_leftTerm_a_qpow b q hq) hdominated
  simpa [leftSeries] using ht

/-- The finite numerator `(q^(N+1);q)_m` tends to one. -/
theorem tendsto_finite_aParameterPoch (q : ℂ)
    (hq : ‖q‖ < 1) (m : ℕ) :
    Tendsto
      (fun N : ℕ =>
        RNotes.Upstream.finiteQPoch (q ^ N * q) q m)
      atTop (𝓝 1) := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      rw [show (1 : ℂ) = 1 * 1 by ring]
      apply ih.mul
      have ht :=
        (tendsto_aParameter_mul_q_zero q hq).mul_const (q ^ m)
      simpa using tendsto_const_nhds.sub ht

/-- The finite numerator has a uniform exponential bound along `a=q^N`. -/
theorem norm_finite_aParameterPoch_le (q : ℂ)
    (hq : ‖q‖ < 1) (N m : ℕ) :
    ‖RNotes.Upstream.finiteQPoch (q ^ N * q) q m‖ ≤
      (1 + ‖q‖) ^ m := by
  have heq :
      RNotes.Upstream.finiteQPoch (q ^ N * q) q m =
        Entry_1_3_2.scaledFinitePoch
          1 (-(q ^ N * q)) q m := by
    simpa using
      Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
        1 (-(q ^ N * q)) q (one_ne_zero : (1 : ℂ) ≠ 0) m
  have hbound :=
    Entry_1_3_2.norm_scaledFinitePoch_le_general
      1 (-(q ^ N * q)) q hq m
  have hqpowN : ‖q‖ ^ N ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  have hparam : ‖q ^ N * q‖ ≤ ‖q‖ := by
    rw [norm_mul, norm_pow]
    nlinarith [norm_nonneg q]
  rw [heq]
  rw [norm_neg, norm_one] at hbound
  exact hbound.trans
    (pow_le_pow_left₀ (by positivity)
      (by linarith) m)

/-- The part of the right summand independent of `a`. -/
noncomputable def rightTailCoefficient (b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * b ^ n * q ^ (n ^ 2) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The source-right term factors into its finite numerator and fixed tail. -/
theorem rightTerm_eq_finite_mul_tail (a b q : ℂ) (n : ℕ) :
    rightTerm a b q n =
      RNotes.Upstream.finiteQPoch (a * q) q (2 * n) *
        rightTailCoefficient b q n := by
  unfold rightTerm rightTailCoefficient
  ring

/-- The source-right terms are continuous along `a=q^N → 0`. -/
theorem tendsto_rightTerm_a_qpow (b q : ℂ)
    (hq : ‖q‖ < 1) (n : ℕ) :
    Tendsto (fun N : ℕ => rightTerm (q ^ N) b q n)
      atTop (𝓝 (rightTerm 0 b q n)) := by
  simpa only [rightTerm_eq_finite_mul_tail, zero_mul,
    Entry_1_3_2.finiteQPoch_zero_parameter] using
    (tendsto_finite_aParameterPoch q hq (2 * n)).mul_const
      (rightTailCoefficient b q n)

/--
The exponential finite-product bound can be absorbed into a quadratic theta
majorant.
-/
theorem scaled_theta_majorant_eq (b q : ℂ) (n : ℕ) :
    (1 + ‖q‖) ^ (2 * n) *
        ‖thetaNatTerm (b * q) (q ^ 2) n‖ =
      ‖thetaNatTerm
        ((((1 + ‖q‖) ^ 2 : ℝ) : ℂ) * (b * q))
        (q ^ 2) n‖ := by
  simp only [thetaNatTerm, norm_mul, norm_pow, mul_pow,
    Complex.norm_real, Real.norm_of_nonneg (sq_nonneg (1 + ‖q‖))]
  rw [show (1 + ‖q‖) ^ (2 * n) =
      ((1 + ‖q‖) ^ 2) ^ n by rw [← pow_mul]]
  ring

/-- The source-right series is continuous along `a=q^N → 0`. -/
theorem tendsto_rightSeries_a_qpow (b q : ℂ)
    (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => rightSeries (q ^ N) b q)
      atTop (𝓝 (rightSeries 0 b q)) := by
  have hq2 : ‖q ^ 2‖ < 1 :=
    Heine.norm_sq_lt_one q hq
  have hq2inf :
      qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q ^ 2) (q ^ 2) hq2 hq2
  obtain ⟨C, hC⟩ :=
    exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2 hq2inf
  let c : ℂ := (((1 + ‖q‖) ^ 2 : ℝ) : ℂ) * (b * q)
  have hbound :
      Summable (fun n : ℕ =>
        C * ‖thetaNatTerm c (q ^ 2) n‖) :=
    (summable_thetaNatTerm c (q ^ 2) hq2).norm.mul_left C
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖rightTerm (q ^ N) b q n‖ ≤
          C * ‖thetaNatTerm c (q ^ 2) n‖ := by
    apply Eventually.of_forall
    intro N n
    rw [rightTerm_eq_finite_mul_tail, norm_mul,
      rightTailCoefficient, div_eq_mul_inv]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc
      ‖RNotes.Upstream.finiteQPoch (q ^ N * q) q (2 * n)‖ *
            (‖b‖ ^ n * ‖q‖ ^ (n ^ 2) *
              ‖(RNotes.Upstream.finiteQPoch
                (q ^ 2) (q ^ 2) n)⁻¹‖) ≤
          (1 + ‖q‖) ^ (2 * n) *
            (‖b‖ ^ n * ‖q‖ ^ (n ^ 2) * C) :=
        mul_le_mul
          (norm_finite_aParameterPoch_le q hq N (2 * n))
          (mul_le_mul_of_nonneg_left (hC n)
            (mul_nonneg (pow_nonneg (norm_nonneg b) n)
              (pow_nonneg (norm_nonneg q) (n ^ 2))))
          (by positivity) (by positivity)
      _ = C * ‖thetaNatTerm c (q ^ 2) n‖ := by
        have hx :
            ‖b‖ ^ n * ‖q‖ ^ (n ^ 2) =
              ‖thetaNatTerm (b * q) (q ^ 2) n‖ := by
          simpa only [norm_mul, norm_pow] using
            norm_b_pow_mul_q_square b q n
        calc
          (1 + ‖q‖) ^ (2 * n) *
                (‖b‖ ^ n * ‖q‖ ^ (n ^ 2) * C) =
              C * ((1 + ‖q‖) ^ (2 * n) *
                (‖b‖ ^ n * ‖q‖ ^ (n ^ 2))) := by ring
          _ = C * ((1 + ‖q‖) ^ (2 * n) *
                ‖thetaNatTerm (b * q) (q ^ 2) n‖) := by rw [hx]
          _ = C * ‖thetaNatTerm
                ((((1 + ‖q‖) ^ 2 : ℝ) : ℂ) * (b * q))
                (q ^ 2) n‖ := by
            rw [scaled_theta_majorant_eq]
          _ = C * ‖thetaNatTerm c (q ^ 2) n‖ := by rfl
  have ht :=
    tendsto_tsum_of_dominated_convergence hbound
      (tendsto_rightTerm_a_qpow b q hq) hdominated
  simpa [rightSeries] using ht

/-- The infinite product `(q^(N+1);q)_∞` tends to one. -/
theorem tendsto_aParameterProduct_one (q : ℂ)
    (hq : ‖q‖ < 1) :
    Tendsto
      (fun N : ℕ => qPochhammerInfinity (q ^ N * q) q)
      atTop (𝓝 1) := by
  simpa [mul_comm] using
    tendsto_qPochhammerInfinity_parameter_qpow q q hq

/-- The denominator-cleared identity extends continuously to `a=0`. -/
theorem crossMultiplied_a_zero (b q : ℂ)
    (hsource : sourceDomain 0 b q) (hq0 : q ≠ 0) :
    crossMultipliedStatement 0 b q := by
  have hequality (N : ℕ) :
      qPochhammerInfinity (q ^ N * q) q *
          qPochhammerInfinity (b * q) (q ^ 2) *
          leftSeries (q ^ N) b q =
        rightSeries (q ^ N) b q := by
    have hsourceN :=
      sourceDomain_qpow b q hsource.1 hsource.2.2 N
    have haq :
        q ^ N * q ≠ 0 :=
      mul_ne_zero (pow_ne_zero N hq0) hq0
    simpa [crossMultipliedStatement] using
      crossMultiplied_of_ne_zero
        (q ^ N) b q hsourceN haq hq0
  have hleft :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity (q ^ N * q) q *
            qPochhammerInfinity (b * q) (q ^ 2) *
            leftSeries (q ^ N) b q)
        atTop
        (𝓝
          (qPochhammerInfinity (b * q) (q ^ 2) *
            leftSeries 0 b q)) := by
    simpa using
      ((tendsto_aParameterProduct_one q hsource.1).mul_const
        (qPochhammerInfinity (b * q) (q ^ 2))).mul
          (tendsto_leftSeries_a_qpow b q hsource.1 hsource.2.2)
  have hright :=
    tendsto_rightSeries_a_qpow b q hsource.1
  have hlimit :=
    tendsto_nhds_unique
      (hleft.congr' (Eventually.of_forall hequality)) hright
  rw [crossMultipliedStatement]
  simpa [qPochhammerInfinity, qPochhammerFactor] using hlimit

/-! ## Source relation and capstone theorems -/

/--
The two controlled series limits and their pointwise Heine equality record
the exact relation between the source identity and Theorem 1.2.1.
-/
theorem relationToHeineLimit (a b q : ℂ)
    (hsource : sourceDomain a b q)
    (haq : a * q ≠ 0) (hq0 : q ≠ 0) :
    Tendsto
        (fun N : ℕ =>
          deformedRightSeries a b q (auxiliaryParameter a b q N))
        atTop (𝓝 (rightSeries a b q)) ∧
      Tendsto
        (fun N : ℕ =>
          deformedLeftSeries a b q (auxiliaryParameter a b q N))
        atTop (𝓝 (leftSeries a b q)) ∧
      ∀ N : ℕ,
        qPochhammerInfinity (auxiliaryParameter a b q N) (q ^ 2) *
            deformedRightSeries a b q (auxiliaryParameter a b q N) =
          qPochhammerInfinity (a * q) q *
            qPochhammerInfinity (b * q) (q ^ 2) *
            deformedLeftSeries a b q
              (auxiliaryParameter a b q N) :=
  ⟨tendsto_deformedRightSeries a b q hsource,
    tendsto_deformedLeftSeries a b q hsource,
    heine_deformed_identity a b q hsource haq hq0⟩

/-- Entry 1.4.3 in denominator-cleared form on the whole printed domain. -/
theorem crossMultiplied (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    crossMultipliedStatement a b q := by
  by_cases hq0 : q = 0
  · subst q
    exact crossMultiplied_q_zero a b
  by_cases ha : a = 0
  · subst a
    exact crossMultiplied_a_zero b q hsource hq0
  · exact crossMultiplied_of_ne_zero a b q hsource
      (mul_ne_zero ha hq0) hq0

/-- The two source product denominators are nonzero. -/
theorem sourceProducts_ne_zero (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    qPochhammerInfinity (a * q) q ≠ 0 ∧
      qPochhammerInfinity (b * q) (q ^ 2) ≠ 0 := by
  constructor
  · exact qPochhammerInfinity_ne_zero_of_norm_lt_one
      (a * q) q hsource.2.1 hsource.1
  · exact qPochhammerInfinity_ne_zero_of_norm_lt_one
      (b * q) (q ^ 2) (norm_bq_lt_one a b q hsource)
      (norm_q_sq_lt_one a b q hsource)

/-- The quotient identity exactly as printed in Entry 1.4.3. -/
theorem regularLocus (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    regularLocusStatement a b q := by
  have hproducts := sourceProducts_ne_zero a b q hsource
  have hcross := crossMultiplied a b q hsource
  rw [crossMultipliedStatement] at hcross
  rw [regularLocusStatement]
  apply (eq_div_iff (mul_ne_zero hproducts.1 hproducts.2)).mpr
  simpa [mul_assoc, mul_comm, mul_left_comm] using hcross

end RNotes.PartII.Chapter01.Entry_1_4_3


