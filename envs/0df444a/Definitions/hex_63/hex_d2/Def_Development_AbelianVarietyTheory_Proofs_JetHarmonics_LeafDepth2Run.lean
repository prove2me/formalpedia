-- Prove2me | Definitions.hex_63.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LeafDepth2Run
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_LeafDepth2Run
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:17:45.997048+00:00
-- url     : https://prove2.me/theorems/63d2e391-f269-582c-bceb-7b3290e24ebc
-- title:
--   Leaf Depth2 Run
-- statement:
--   Definitions and structural lemmas for Leaf Depth2 Run, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LeafDepth2Run.lean

import Mathlib
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_96.hex_38.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HostFieldTwoConjugatePlacesOverTwoStatement
import Definitions.hex_da.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DepthAtTwoOfUnscaledDepthBoundStatement
import Definitions.hex_56.hex_69.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValuationBoundAtResidueCharacteristicStatement
import Definitions.hex_8a.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SizesBoundAtTwoFirstRowsWeightsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthCond Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF (AvFSt HTFSt UpFSt)
open GlobalTheory.RunDepth GlobalTheory.CharDepth


