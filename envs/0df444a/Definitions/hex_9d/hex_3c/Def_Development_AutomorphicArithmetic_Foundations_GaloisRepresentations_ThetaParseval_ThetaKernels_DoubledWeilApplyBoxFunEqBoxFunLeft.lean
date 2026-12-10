-- Prove2me | Definitions.hex_9d.hex_3c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_DoubledWeilApplyBoxFunEqBoxFunLeft
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_DoubledWeilApplyBoxFunEqBoxFunLeft
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T06:44:32.008142+00:00
-- url     : https://prove2.me/theorems/9d3c9728-d56a-5ad6-9fa9-7ca81754aa63
-- title:
--   Doubled Weil Apply Box Fun Eq Box Fun Left
-- statement:
--   Definitions and structural lemmas for Doubled Weil Apply Box Fun Eq Box Fun Left, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/DoubledWeilApplyBoxFunEqBoxFunLeft.lean

import Definitions.hex_2f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledTargetWeilTransportRestrictFirstFactorStatement
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_7c.hex_61.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_RestrictBoxFunK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
end


