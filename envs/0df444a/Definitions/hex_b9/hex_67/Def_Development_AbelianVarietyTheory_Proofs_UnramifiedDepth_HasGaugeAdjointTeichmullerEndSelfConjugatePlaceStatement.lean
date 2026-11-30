-- Prove2me | Definitions.hex_b9.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HasGaugeAdjointTeichmullerEndSelfConjugatePlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HasGaugeAdjointTeichmullerEndSelfConjugatePlaceStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:15:25.141887+00:00
-- url     : https://prove2.me/theorems/b967d48e-6cb4-59b0-8c3d-9b6e88ac4eea
-- title:
--   Has Gauge Adjoint Teichmuller End Self Conjugate Place Statement
-- statement:
--   Definitions and structural lemmas for Has Gauge Adjoint Teichmuller End Self Conjugate Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/HasGaugeAdjointTeichmullerEndSelfConjugatePlaceStatement.lean

import Mathlib
import Definitions.hex_ca.hex_40.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HasGaugeAdjointTeichmullerEndSelfConjugatePlace
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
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


