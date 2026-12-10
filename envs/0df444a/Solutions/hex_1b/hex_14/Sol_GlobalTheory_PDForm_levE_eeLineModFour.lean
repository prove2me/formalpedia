-- Prove2me | solution 1 for GlobalTheory.PDForm.levE_eeLineModFour
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T09:48:36.564901+00:00
-- url     : https://prove2.me/submissions/8fec3820-4962-434f-b4e8-5ad5b379fd93

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Theorems.hex_ab.hex_2a.Thm_GlobalTheory_DepthExt_map_sq
import Theorems.hex_cb.hex_02.Thm_GlobalTheory_PDA_isLev_sqDP
import Theorems.hex_f9.hex_fe.Thm_GlobalTheory_SqZero_map_sq
import Theorems.hex_c0.hex_2a.Thm_ReciprocityTheory_PGsh_IsPtDer_map_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA
open GlobalTheory GlobalTheory.PDForm
open GlobalTheory.SmoothLift
variable {D : Data} (Λ : Lift D)
namespace GlobalTheory.PDForm
theorem _root_.solution : LevE _ _ _ 2 eeLineModFour := isLev_sqDP (Inhab.map_sq Inhab.span_two_sq _)
end GlobalTheory.PDForm
