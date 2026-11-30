-- Prove2me | solution 1 for GlobalTheory.cartHyp_of_formalBiextension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:28:28.051104+00:00
-- url     : https://prove2.me/submissions/06c597ab-29c5-4d0b-ab1b-29e2dad16ef6

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_90.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CartHypOfIntegralGaugedFormalGroupLawStatement
import Definitions.hex_ba.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HasGaugeAdjointLieProjectorsPairDataStatement
import Definitions.hex_f9.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawPairDataStatement
import Definitions.hex_63.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HasGaugeAdjointTeichmullerEndPairPlacesStatement
import Definitions.hex_b3.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CartHypOfFormalBiextension
import Theorems.hex_ba.hex_6b.Thm_GlobalTheory_T_cartHyp_of_integralGaugedFormalGroupLaw
import Theorems.hex_f8.hex_af.Thm_GlobalTheory_T_hasGaugeAdjointLieProjectors_pairData
import Theorems.hex_60.hex_b9.Thm_GlobalTheory_T_hasGaugeAdjointTeichmullerEnd_pair_places
import Theorems.hex_43.hex_24.Thm_GlobalTheory_T_isIntegralGaugedFormalGroupLaw_pairData


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : CartFBSt := by
  intro C _ _ V O _ _ dd Y d _ I _ p
  exact GlobalTheory.T.cartHyp_of_integralGaugedFormalGroupLaw C V d I (Fin dd) (Y.raw p) (GlobalTheory.T.isIntegralGaugedFormalGroupLaw_pairData C V O dd Y d I p)
    (GlobalTheory.T.hasGaugeAdjointLieProjectors_pairData C V O dd Y d I p) (GlobalTheory.T.hasGaugeAdjointTeichmullerEnd_pair_places C V O dd Y d I p)
end GlobalTheory
