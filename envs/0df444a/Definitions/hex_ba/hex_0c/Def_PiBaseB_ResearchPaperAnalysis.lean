-- Prove2me | Definitions.hex_ba.hex_0c.Def_PiBaseB_ResearchPaperAnalysis
-- name    : PiBaseB_ResearchPaperAnalysis
-- status  : Definition
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:12:11.481496+00:00
-- url     : https://prove2.me/theorems/ba0c9500-e3ed-5fdd-bea3-8ef2fa2d5c2c
-- title:
--   Interpolation minors and their analytic error terms
-- statement:
--   The row and column indices specify which derivatives and monomials enter the matrix. For a choice of columns the definitions give the square minor, its mean row weight, and the collision and remainder terms used to estimate its determinant.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchPaperAnalysis.lean

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation

/-!
# Interpolation, simplex estimates, analytic estimate and parameters in the paper

The analytic proof adapts `OAI.PiExponent.LiteralAnalytic` from the openai/math
repository at commit 3344da59991ed94f9ba711217b29c1d760badfa6 (Apache 2.0).
It applies to each finite tuple of approximations before any geometric or
arithmetic parameter selection.
-/

open scoped BigOperators Topology
open Filter OAI OAI.PiExponent
open PiNormality.RestrictedComparison (collisionConstant)

namespace PiNormality.PaperAnalysis

/-- Finite input to the analytic estimate. The transverse cutoff and the
fraction used to count colliding rows can be arbitrary positive real numbers.
The logarithmic weight lower bound can in particular be the minimum. -/
structure AnalyticData (nu : ℝ) where
  m : ℕ
  K : ℕ
  w0 : ℚ
  v0 : ℚ
  theta : ℚ
  F0 : ℝ
  wstar : ℝ
  A : ℝ
  eta : ℝ
  p : Fin m → ℤ
  q : Fin m → ℕ
  K_pos : 1 ≤ K
  w0_pos : 0 < (w0:ℝ)
  v0_pos : 0 < (v0:ℝ)
  theta_pos : 0 < (theta:ℝ)
  F0_pos : 0 < F0
  wstar_pos : 0 < wstar
  A_pos : 0 < A
  eta_pos : 0 < eta
  q_two_le : ∀ i, 2 ≤ q i
  wstar_lower : ∀ i, wstar ≤ MatrixArithmetic.logWeights q i
  approximations : ∀ i, |Real.pi - (p i:ℝ)/q i| ≤ (q i:ℝ)^(-nu)

namespace AnalyticData

variable {nu : ℝ} (d : AnalyticData nu)

noncomputable def translationError : ℝ :=
  nu/d.F0 + Real.log 2/d.v0 + (Real.log 4 + Real.log (2*(d.K:ℝ)) + nu)/d.wstar

noncomputable def holomorphicError : ℝ :=
  100*(d.K:ℝ)/d.w0 + Real.log 2/d.v0 + Real.log (200*(d.K:ℝ))/d.wstar

noncomputable def analyticError : ℝ := d.translationError + d.holomorphicError

end AnalyticData

abbrev Row {nu : ℝ} (d : AnalyticData nu) (H : ℝ) :=
  InterpolationMatrix.Row d.K d.v0 d.theta
    (MatrixArithmetic.logWeights d.q) H

abbrev Column {nu : ℝ} (d : AnalyticData nu) (H : ℝ) :=
  InterpolationMatrix.Column d.w0 (MatrixArithmetic.logWeights d.q) H

noncomputable def actualMinor {nu : ℝ} (d : AnalyticData nu) (H : ℝ)
    (selection : Row d H → Column d H) : Matrix (Row d H) (Row d H) ℂ :=
  MatrixArithmetic.selectedMinor d.K d.w0 d.v0 d.theta d.F0 H
    d.p d.q selection

noncomputable def actualMean {nu : ℝ} (d : AnalyticData nu) (H : ℝ) : ℝ :=
  MatrixArithmetic.meanRowWeight d.K d.v0 d.theta d.q H

noncomputable def actualRowCount {nu : ℝ} (d : AnalyticData nu) (H : ℝ) : ℕ :=
  Fintype.card (Row d H)

noncomputable def lowIndexCount {nu : ℝ} (d : AnalyticData nu) (H : ℝ) : ℕ :=
  (realWeightedSimplex (MatrixArithmetic.logWeights d.q)
    ((d.A : ℝ) * H)).card

noncomputable def collisionRate {nu : ℝ} (d : AnalyticData nu) (H : ℝ) : ℝ :=
  collisionConstant * d.eta ^ 2 * (actualRowCount d H : ℝ) /
    (H * (lowIndexCount d H : ℝ))

noncomputable def fixedWeights {nu : ℝ} (d : AnalyticData nu) : Fin d.m → ℝ :=
  MatrixArithmetic.logWeights d.q

abbrev Transverse {nu : ℝ} (d : AnalyticData nu) (H : ℝ) :=
  ↥(MatrixTranslation.transverseIndices (fixedWeights d) H)

noncomputable def beta {nu : ℝ} (d : AnalyticData nu) {H : ℝ} (r : Row d H) : Fin d.m →₀ ℕ :=
  InterpolationMatrix.exponentVector (fun i => r.2.1 i.succ)

abbrev RowChoice {nu : ℝ} (d : AnalyticData nu) (H : ℝ) (r : Row d H) :=
  RowTranslation.RowChoices (MatrixTranslation.transverseIndices (fixedWeights d) H)
    (beta d r) (r.2.1 0)

abbrev ChoiceFamily {nu : ℝ} (d : AnalyticData nu) (H : ℝ) :=
  ∀ r : Row d H, RowChoice d H r

noncomputable def indexWeight {nu : ℝ} (d : AnalyticData nu) {H : ℝ} (a : Transverse d H) : ℝ :=
  MatrixTranslationBounds.weight (fixedWeights d) (fun i => a.1 i)

noncomputable def rowWeight {nu : ℝ} (d : AnalyticData nu) {H : ℝ} (r : Row d H) : ℝ :=
  MatrixTranslationBounds.weight (fixedWeights d) (fun i => beta d r i)

noncomputable def choiceScalar {nu : ℝ} (d : AnalyticData nu) {H : ℝ}
    (r : Row d H) (t : RowChoice d H r) : ℂ :=
  RowTranslation.rowScalar
    (fun i => (r.1.val : ℂ) *
      (MatrixArithmetic.rationalCenters d.p d.q i - logarithmicPeriod))
    (fun i => RowTranslation.tail
      (MatrixArithmetic.truncationOrders d.q d.F0 d.v0 i) (PowerSeries.log ℂ))
    (beta d r) t.1.1 t.2.1 t.2.2

noncomputable def choiceMatrix {nu : ℝ} (d : AnalyticData nu) {H : ℝ}
    (selection : Row d H → Column d H) (f : ChoiceFamily d H) : Matrix (Row d H) (Row d H) ℂ :=
  fun r c => PowerSeries.coeff (r.2.1 0 - (f r).2.2)
    ((MatrixTranslation.periodMonomial r.1.val logarithmicPeriod
      ((selection c).1 0) (fun i => (selection c).1 i.succ)).coeff (f r).1.1)

noncomputable def analyticRemainder {nu : ℝ} (d : AnalyticData nu) (H : ℝ) : ℝ :=
  Collision.collisionRemainder (actualRowCount d H) H +
    Real.log (translationTermCount d.m d.v0 H : ℝ) / H

end PiNormality.PaperAnalysis


