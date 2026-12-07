-- Prove2me | Definitions.hex_d6.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LeafDepthAllRun
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_LeafDepthAllRun
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:40:32.224584+00:00
-- url     : https://prove2.me/theorems/d60e3d6e-ca47-5573-8221-93083981eceb
-- title:
--   Leaf Depth All Run
-- statement:
--   Definitions and structural lemmas for Leaf Depth All Run, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LeafDepthAllRun.lean

import Mathlib
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_85.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DepthTableGoodPrimesOfChartFormStatement
import Definitions.hex_63.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LeafDepth2Run
import Definitions.hex_01.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_KLeSubOneOfLt
import Definitions.hex_58.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LeafDepthLevelRun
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


