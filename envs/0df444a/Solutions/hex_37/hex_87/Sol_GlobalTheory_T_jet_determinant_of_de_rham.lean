-- Prove2me | solution 1 for GlobalTheory.T.jet_determinant_of_de_rham
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:35:29.348363+00:00
-- url     : https://prove2.me/submissions/9af060ac-bd5e-44fc-908c-39e51cb65132

import Mathlib
import Definitions.hex_9d.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetDeterminantOfDeRham
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_f9.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetDeterminantOfDeRhamStatement
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_9c.hex_a1.Thm_GlobalTheory_LatJet_An_Det_jetDet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatJet.An
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.AbelianDeRham → JetCalc → JetDet := by
  first | exact @GlobalTheory.LatJet.An.Det.jetDet | exact GlobalTheory.LatJet.An.Det.jetDet | (intros; apply GlobalTheory.LatJet.An.Det.jetDet <;> assumption)
end _root_.GlobalTheory.T
