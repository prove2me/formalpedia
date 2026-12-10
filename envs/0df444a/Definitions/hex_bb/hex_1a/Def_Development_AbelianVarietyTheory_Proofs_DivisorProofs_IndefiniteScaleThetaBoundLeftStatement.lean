-- Prove2me | Definitions.hex_bb.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaBoundLeftStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaBoundLeftStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T04:59:54.601658+00:00
-- url     : https://prove2.me/theorems/bb1a60c1-060f-5042-a5b9-7a32db001a44
-- title:
--   Indefinite Scale Theta Bound Left Statement
-- statement:
--   Definitions and structural lemmas for Indefinite Scale Theta Bound Left Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteScaleThetaBoundLeftStatement.lean

import Mathlib
import Definitions.hex_d9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaBoundLeft
import Definitions.hex_66.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_RealTB
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.L2.Pj Formalism.IndefR.FWT
attribute [local instance] Formalism.BasicNotions.Host.cmStar


