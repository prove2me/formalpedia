-- Prove2me | Definitions.hex_28.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLinearCoordinatesRationalSurjectiveOfCM
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLinearCoordinatesRationalSurjectiveOfCM
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T21:19:49.194617+00:00
-- url     : https://prove2.me/theorems/2859266c-6ffa-5cce-b27d-2b1dec3d8112
-- title:
--   Adelic Linear Coordinates Rational Surjective Of CM
-- statement:
--   Definitions and structural lemmas for Adelic Linear Coordinates Rational Surjective Of CM, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicLinearCoordinatesRationalSurjectiveOfCM.lean

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped ContDiff


