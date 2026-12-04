-- Prove2me | Definitions.hex_af.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermitianNondegenerateNegTraceZeroSmulInvSkewHStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermitianNondegenerateNegTraceZeroSmulInvSkewHStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:36:40.484579+00:00
-- url     : https://prove2.me/theorems/af6da55d-a96e-5ba3-91f8-d9fd501450a0
-- title:
--   Is Hermitian Nondegenerate Neg Trace Zero Smul Inv Skew HStatement
-- statement:
--   Definitions and structural lemmas for Is Hermitian Nondegenerate Neg Trace Zero Smul Inv Skew HStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHermitianNondegenerateNegTraceZeroSmulInvSkewHStatement.lean

import Mathlib
import Definitions.hex_12.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermitianNondegenerateNegTraceZeroSmulInvSkewH
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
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


