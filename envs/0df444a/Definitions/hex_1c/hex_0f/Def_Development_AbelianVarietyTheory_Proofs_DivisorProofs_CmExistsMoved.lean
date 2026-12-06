-- Prove2me | Definitions.hex_1c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmExistsMoved
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmExistsMoved
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T20:05:20.209022+00:00
-- url     : https://prove2.me/theorems/1c0fa555-6877-5536-b7a2-448585a71984
-- title:
--   Cm Exists Moved
-- statement:
--   Definitions and structural lemmas for Cm Exists Moved, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmExistsMoved.lean

import Mathlib
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureUAt
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HoweLocal
open scoped TensorProduct Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.HoweLocal
end GlobalTheory.HoweLocal


