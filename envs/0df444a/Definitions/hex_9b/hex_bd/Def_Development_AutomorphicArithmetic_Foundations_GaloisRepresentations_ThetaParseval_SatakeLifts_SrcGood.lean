-- Prove2me | Definitions.hex_9b.hex_bd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SatakeLifts_SrcGood
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SatakeLifts_SrcGood
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T18:22:42.651368+00:00
-- url     : https://prove2.me/theorems/9bbd1bb1-8cca-5430-a9cf-a149d0387fc0
-- title:
--   Src Good
-- statement:
--   Definitions and structural lemmas for Src Good, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/SatakeLifts/SrcGood.lean

import Mathlib
import Definitions.hex_42.hex_09.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SatakeLifts_PairOfLiftAlt
import Definitions.hex_ae.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacTwistMapSurjective
import Definitions.hex_49.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvTransposeInvTranspose
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL UpperTheory.Gal.TP.Loc
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


