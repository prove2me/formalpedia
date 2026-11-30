-- Prove2me | Definitions.hex_c4.hex_94.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XFibHess
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_XFibHess
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:17:16.28975+00:00
-- url     : https://prove2.me/theorems/c49472d8-4bfa-4f44-a0a3-c7f9d2014f80
-- title:
--   XFib Hess
-- statement:
--   Definitions and structural lemmas for XFib Hess, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XFibHess.lean

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_bf.hex_c6.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_SecondDerivativeOfEventuallyEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
namespace PositivityTheory.Xgp.fib_hess
noncomputable def tl (d : ℕ) : (Fin (d + 1) → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℂ) (Fin.succ i)
noncomputable def hm {d : ℕ} (H : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) :
    Matrix (Fin d) (Fin d) ℂ := fun i j =>
  ((H (Pi.single i 1) (Pi.single j 1)
      + H (Complex.I • Pi.single i 1) (Complex.I • Pi.single j 1) : ℝ) +
    Complex.I * ((H (Pi.single i 1) (Complex.I • Pi.single j 1)
      - H (Complex.I • Pi.single i 1) (Pi.single j 1) : ℝ))) / 4
end PositivityTheory.Xgp.fib_hess


