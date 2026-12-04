-- Prove2me | Definitions.hex_ce.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaLimit
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaLimit
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T12:02:38.727958+00:00
-- url     : https://prove2.me/theorems/ce454f2d-8ca6-5892-a1f0-43679a12a4ba
-- title:
--   Indefinite Scale Theta Limit
-- statement:
--   Definitions and structural lemmas for Indefinite Scale Theta Limit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteScaleThetaLimit.lean

import Mathlib
import Definitions.hex_c9.hex_df.Def_Formalism_LocalToGlobal_IndefiniteReal_RealPins
import Definitions.hex_35.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfSEEofTT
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
namespace GlobalTheory.Div.SeeIsoClose
end GlobalTheory.Div.SeeIsoClose


