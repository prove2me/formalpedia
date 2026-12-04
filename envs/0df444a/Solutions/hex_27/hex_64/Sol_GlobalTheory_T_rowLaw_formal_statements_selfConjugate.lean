-- Prove2me | solution 1 for GlobalTheory.T.rowLaw_formal_statements_selfConjugate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:07:54.836957+00:00
-- url     : https://prove2.me/submissions/06f10859-9508-4029-9ab6-2328907966b8

import Mathlib
import Definitions.hex_98.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_RowLawFormalStatementsSelfConjugate
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_c3.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_RowLawFormalStatementsSelfConjugateStatement
import Theorems.hex_64.hex_74.Thm_GlobalTheory_RowLaw_formal_statements_selfConj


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : CartSelfSt ∧ AxesSelfSt ∧ GermZeroSelfConjugate ∧ CEqSelfSt ∧ IndependenceBoundSelfConjugate := by
  first | exact @GlobalTheory.RowLaw.formal_statements_selfConj | exact GlobalTheory.RowLaw.formal_statements_selfConj | (intros; apply GlobalTheory.RowLaw.formal_statements_selfConj <;> assumption)
end _root_.GlobalTheory.T
