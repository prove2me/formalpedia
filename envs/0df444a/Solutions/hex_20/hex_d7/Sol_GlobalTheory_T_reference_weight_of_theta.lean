-- Prove2me | solution 1 for GlobalTheory.T.reference_weight_of_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T01:00:21.552881+00:00
-- url     : https://prove2.me/submissions/b62e2bf7-fba3-483d-b6be-78679a53fb24

import Mathlib
import Definitions.hex_82.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReferenceWeightOfTheta
import Definitions.hex_4d.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EightDvdNCol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_30.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReferenceWeightOfThetaStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_9b.hex_e5.Thm_GlobalTheory_RefSum_ToWeight_refW_of_refTheta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatTw GlobalTheory.SlopeRec GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.RefSum
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → Size → FlatDeg → RefTheta → RefW := by
  first | exact @GlobalTheory.RefSum.ToWeight.refW_of_refTheta | exact GlobalTheory.RefSum.ToWeight.refW_of_refTheta | (intros; apply GlobalTheory.RefSum.ToWeight.refW_of_refTheta <;> assumption)
end _root_.GlobalTheory.T
