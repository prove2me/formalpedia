-- Prove2me | Definitions.hex_7e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTwistedCentralizerBlockIff
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTwistedCentralizerBlockIff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T10:58:34.748476+00:00
-- url     : https://prove2.me/theorems/7eaa329f-21b3-5ea7-8498-86dd64a573b1
-- title:
--   Mem Twisted Centralizer Block Iff
-- statement:
--   Definitions and structural lemmas for Mem Twisted Centralizer Block Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemTwistedCentralizerBlockIff.lean

import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_72.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfIntertwineOfIsCoprimeCharpoly
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.LeviDesc.CentPar
variable {E : Type} [Field E] [NumberField E]
end GlobalTheory.LeviDesc.CentPar


