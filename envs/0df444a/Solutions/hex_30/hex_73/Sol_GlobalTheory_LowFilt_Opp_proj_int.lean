-- Prove2me | solution 1 for GlobalTheory.LowFilt.Opp.proj_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T00:33:28.263488+00:00
-- url     : https://prove2.me/submissions/4ac58445-b5e0-4eb9-9ca0-dbcc24a97c45

import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_76.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOppositeIsotropicPair
import Theorems.hex_26.hex_26.Thm_GlobalTheory_LowFilt_Opp_proj_quot_of_sat
import Theorems.hex_6f.hex_d4.Thm_GlobalTheory_LowFilt_Opp_fin_int
import Theorems.hex_ca.hex_40.Thm_GlobalTheory_LowFilt_Opp_sat_int
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
open GlobalTheory GlobalTheory.LowFilt GlobalTheory.LowFilt.Opp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {Z : Submodule (𝓞 E) D.La}
namespace GlobalTheory.LowFilt.Opp
theorem _root_.solution (hZ : IsIsoSat D Z) : Module.Projective ℤ (D.La ⧸ Z.restrictScalars ℤ) := by
  haveI := fin_int D
  exact proj_quot_of_sat _ fun a ha y hy => sat_int hZ a ha y hy
end GlobalTheory.LowFilt.Opp
