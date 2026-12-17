-- Prove2me | solution 1 for GlobalTheory.T.finiteDatum_dependsOnlyAtBadPlaces_firstCoupledStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:23:28.720762+00:00
-- url     : https://prove2.me/submissions/d25af84b-7603-4fdf-9493-871bfd54ebc5

import Mathlib
import Definitions.hex_1a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumDependsOnlyAtBadPlacesFirstCoupledSte
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_76.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumDependsOnlyAtBadPlacesFirstCoupledSteStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_39.hex_c3.Thm_GlobalTheory_TwV_AwayCpl_ptAway_cpl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => ∀ i hi, i = t.m2 → PtAway A a i hi) := by
  first | exact @GlobalTheory.TwV.AwayCpl.ptAway_cpl | exact GlobalTheory.TwV.AwayCpl.ptAway_cpl | (intros; apply GlobalTheory.TwV.AwayCpl.ptAway_cpl <;> assumption)
end _root_.GlobalTheory.T
