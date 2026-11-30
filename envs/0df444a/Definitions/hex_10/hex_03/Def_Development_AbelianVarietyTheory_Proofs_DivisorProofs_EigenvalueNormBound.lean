-- Prove2me | Definitions.hex_10.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvalueNormBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvalueNormBound
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:33:44.135661+00:00
-- url     : https://prove2.me/theorems/1003b8e8-7756-5cb2-bd2b-349d0121a698
-- title:
--   Eigenvalue Norm Bound
-- statement:
--   Definitions and structural lemmas for Eigenvalue Norm Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenvalueNormBound.lean

import Mathlib
import Definitions.hex_d3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMemConj
import Definitions.hex_94.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvalueIntegralNormBound
import Definitions.hex_a9.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonEigenvectorRhoAdjoinRootEmbeddingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.StabFin
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.StabFin
end GlobalTheory.StabFin


