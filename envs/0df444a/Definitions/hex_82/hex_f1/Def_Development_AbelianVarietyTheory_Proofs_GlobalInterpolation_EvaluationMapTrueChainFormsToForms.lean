-- Prove2me | Definitions.hex_82.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EvaluationMapTrueChainFormsToForms
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EvaluationMapTrueChainFormsToForms
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T20:11:55.955611+00:00
-- url     : https://prove2.me/theorems/82f10805-a86a-5e8d-94c9-6176a46b06c8
-- title:
--   Evaluation Map True Chain Forms To Forms
-- statement:
--   Definitions and structural lemmas for Evaluation Map True Chain Forms To Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EvaluationMapTrueChainFormsToForms.lean

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_90.hex_37.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueWeightsEqDescentShiftedWeightsInterlaceStatement
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_a5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BranchingOk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar


