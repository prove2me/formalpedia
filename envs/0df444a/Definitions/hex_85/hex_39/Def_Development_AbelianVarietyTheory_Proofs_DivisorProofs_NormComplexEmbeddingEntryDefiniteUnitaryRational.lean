-- Prove2me | Definitions.hex_85.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormComplexEmbeddingEntryDefiniteUnitaryRational
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormComplexEmbeddingEntryDefiniteUnitaryRational
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T11:51:05.732026+00:00
-- url     : https://prove2.me/theorems/8539235b-3e1a-57ea-8119-8982ea89fd90
-- title:
--   Norm Complex Embedding Entry Definite Unitary Rational
-- statement:
--   Definitions and structural lemmas for Norm Complex Embedding Entry Definite Unitary Rational, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormComplexEmbeddingEntryDefiniteUnitaryRational.lean

import Definitions.hex_20.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernSum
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
namespace GlobalTheory.BCT.SuppFin
end GlobalTheory.BCT.SuppFin


