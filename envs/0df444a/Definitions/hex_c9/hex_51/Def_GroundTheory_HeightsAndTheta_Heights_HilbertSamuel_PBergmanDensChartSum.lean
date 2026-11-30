-- Prove2me | Definitions.hex_c9.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanDensChartSum
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanDensChartSum
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:08:16.327996+00:00
-- url     : https://prove2.me/theorems/c95108ab-2e28-5670-9816-7f7878295091
-- title:
--   PBergman Dens Chart Sum
-- statement:
--   Definitions and structural lemmas for PBergman Dens Chart Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanDensChartSum.lean

import Mathlib
import Definitions.hex_9f.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensChartSum
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.A
open scoped ENNReal ContDiff ComplexConjugate Matrix
noncomputable section
namespace BergmanDensChartSum
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
variable [MeasurableSpace X] [BorelSpace X]
variable {L : HolLineBundle A}
def densIn (W : Weight L) (dV : SmoothVolume A) (j : Fin A.n) (x : X) : ℝ :=
  chernTopDens W j (A.chart j x) / ((D.factorial : ℝ) * dV.dens j (A.chart j x))
end BergmanDensChartSum
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


