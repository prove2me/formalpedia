-- Prove2me | Definitions.hex_03.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaSumStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaSumStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T14:51:55.524477+00:00
-- url     : https://prove2.me/theorems/03c276ff-d2e0-5b6e-8fef-00f87a552571
-- title:
--   Indefinite Scale Theta Sum Statement
-- statement:
--   Definitions and structural lemmas for Indefinite Scale Theta Sum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteScaleThetaSumStatement.lean

import Mathlib
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaSum
import Definitions.hex_c9.hex_df.Def_Formalism_LocalToGlobal_IndefiniteReal_RealPins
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


