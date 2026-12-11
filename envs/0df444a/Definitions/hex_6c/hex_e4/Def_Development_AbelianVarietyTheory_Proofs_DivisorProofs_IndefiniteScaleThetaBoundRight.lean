-- Prove2me | Definitions.hex_6c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaBoundRight
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaBoundRight
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-11T06:07:01.58792+00:00
-- url     : https://prove2.me/theorems/6ce4124b-fd6c-562b-8c08-06301cda69a9
-- title:
--   Indefinite Scale Theta Bound Right
-- statement:
--   Definitions and structural lemmas for Indefinite Scale Theta Bound Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteScaleThetaBoundRight.lean

import Mathlib
import Definitions.hex_66.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_RealTB
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_02.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowsBOfClauses
import Definitions.hex_fd.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIoExtensionOfWeakCharacterisationFramesStatement
import Definitions.hex_bb.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaBoundLeftStatement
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
namespace GlobalTheory.RowsAtRealTBClose
end GlobalTheory.RowsAtRealTBClose


