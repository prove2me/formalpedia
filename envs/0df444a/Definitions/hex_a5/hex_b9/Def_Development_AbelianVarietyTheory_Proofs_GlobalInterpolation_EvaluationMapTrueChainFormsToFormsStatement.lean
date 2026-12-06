-- Prove2me | Definitions.hex_a5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EvaluationMapTrueChainFormsToFormsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EvaluationMapTrueChainFormsToFormsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T21:21:22.786741+00:00
-- url     : https://prove2.me/theorems/a5b9434f-7c52-59d5-9cc3-75e12c6ce9db
-- title:
--   Evaluation Map True Chain Forms To Forms Statement
-- statement:
--   Definitions and structural lemmas for Evaluation Map True Chain Forms To Forms Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EvaluationMapTrueChainFormsToFormsStatement.lean

import Mathlib
import Definitions.hex_82.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EvaluationMapTrueChainFormsToForms
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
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


