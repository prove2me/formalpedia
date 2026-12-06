-- Prove2me | Definitions.hex_c9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLagrangianSubspaceExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLagrangianSubspaceExists
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T22:44:01.87523+00:00
-- url     : https://prove2.me/theorems/c94d38f5-2fcb-5d7e-ac41-d11c15a0d81e
-- title:
--   Rational Lagrangian Subspace Exists
-- statement:
--   Definitions and structural lemmas for Rational Lagrangian Subspace Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalLagrangianSubspaceExists.lean

import Definitions.hex_db.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulTransposeInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixedLagr
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.MixedLagr
end GlobalTheory.MixedLagr


