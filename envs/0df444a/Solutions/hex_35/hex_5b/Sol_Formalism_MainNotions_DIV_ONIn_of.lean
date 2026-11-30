-- Prove2me | solution 1 for Formalism.MainNotions.DIV.ONIn_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:17:40.711271+00:00
-- url     : https://prove2.me/submissions/b2b651b4-4185-4328-a89f-422a4463e76b

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_9a.hex_67.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NoBoundaryComponentOfAbelianAtGenericPoints
import Definitions.hex_69.hex_c7.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutDivD
import Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
import Definitions.hex_c5.hex_fc.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_RankInputBounds
import Definitions.hex_54.hex_ea.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_GeometricGenericity
import Definitions.hex_38.hex_2f.Def_Formalism_SharpRestriction_Divisibility_IsotypicCorollary
import Definitions.hex_d1.hex_c2.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_PropositionATypePrimesAdmissible
import Theorems.hex_93.hex_d0.Thm_Formalism_MainNotions_DIV_lemma_B_hypotheses_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} {CH : NChoice D} {Xd : DivX D}
namespace Formalism.MainNotions.DIV
theorem _root_.solution (L : SizeData₂ D) (O : PDVN.ONObj D CH Xd) (H : WeightAlgebra.KHyp) (C2 A2 CR CT CRd C6 CA : ℝ)
    (p08 : WeightAlgebra.Conclusion1 L O.X.W H C2 A2 CR CT) (p08' : WeightAlgebra.Conclusion1 L O.X'.W H C2 A2 CR CT) (pA : LiftErrorLocal.ConjugationNormInvariance D L O.X CA)
    (pIn : ThetaNormsAndLinks.Conclusion₂ D L O.X H C2 A2 CR CT CRd)
    (r1 : ThetaNormsAndLinks.Conclusion1 D O.X') (r2 : ThetaNormsAndLinks.Conclusion2 D O.X') (r3b : ThetaNormsAndLinks.CoveringRadiusFunction D O.X' CRd) (rWB : ThetaNormsAndLinks.WeightGeneratorsInLattice D O.X')
    (r11 : ThetaNormsAndLinks.RunConditions D L O.X' H C2 A2 CR CT CRd) (rLK : ThetaNormsAndLinks.LinkLatticesEveryPlace D O.X')
    (p66 : ModuliIntegralCharts.LinkConditions D O.X.P6) (p66' : ModuliIntegralCharts.LinkConditions D O.X'.P6)
    (sLB : LiftErrorLocal.LemmaBStatementAlt D O.X CRd) (sLB' : LiftErrorLocal.LemmaBStatementAlt D O.X' CRd)
    (s02 : CartierLocalBounds.Stmt D Xd O.X.P6 O.c6 C6) (s02' : CartierLocalBounds.Stmt D Xd O.X'.P6 O.c6' C6)
    (a02 : CartierLocalBounds.admitted D Xd O.X.P6 O.c6) (a02' : CartierLocalBounds.admitted D Xd O.X'.P6 O.c6') :
    ONIn L O H C2 A2 CR CT CRd C6 CA := by
  obtain ⟨q1, q2, q3b, -, -, -, -, q10, q11, qA⟩ := pIn
  exact ⟨⟨p08, sLB (lemma_B_hypotheses_of D O.X CRd q1 q2 p66 q3b), q11⟩,
    ⟨p08', sLB' (lemma_B_hypotheses_of D O.X' CRd r1 r2 p66' r3b), rWB, r11⟩, ⟨pA, q10⟩, ⟨qA, rLK⟩,
    ⟨(s02 a02).2.2.2.2, (s02' a02').2.2.2.2⟩⟩
end Formalism.MainNotions.DIV
