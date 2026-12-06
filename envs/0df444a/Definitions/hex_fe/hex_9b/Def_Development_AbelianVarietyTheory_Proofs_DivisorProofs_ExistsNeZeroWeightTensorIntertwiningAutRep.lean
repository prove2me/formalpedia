-- Prove2me | Definitions.hex_fe.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroWeightTensorIntertwiningAutRep
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroWeightTensorIntertwiningAutRep
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:03:28.549322+00:00
-- url     : https://prove2.me/theorems/fe9b58fa-a07a-51b2-a417-1472fd2e5b0b
-- title:
--   Exists Ne Zero Weight Tensor Intertwining Aut Rep
-- statement:
--   Definitions and structural lemmas for Exists Ne Zero Weight Tensor Intertwining Aut Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNeZeroWeightTensorIntertwiningAutRep.lean

import Mathlib
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSplitFinMulSplitInf
import Definitions.hex_2e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitePartAtOwnWeightNeBot
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TrKer
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.BCT.TrKer
end GlobalTheory.BCT.TrKer
end


