-- Prove2me | Definitions.hex_1a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiEmbeddingDeterminantProperty
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiEmbeddingDeterminantProperty
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:29:07.544674+00:00
-- url     : https://prove2.me/theorems/1ae6d9f3-5ed9-5330-99ca-54eaab8e2f75
-- title:
--   Psi Embedding Determinant Property
-- statement:
--   Definitions and structural lemmas for Psi Embedding Determinant Property, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiEmbeddingDeterminantProperty.lean

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_75.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOfPadic
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomsDvrCardEqFinrank
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_a3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiDeterminantElementPropertyStatement
import Definitions.hex_ef.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiDeterminantValuationBoundStatement
import Definitions.hex_de.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiDeterminantRankPropertyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
namespace GlobalTheory.DetInv
end GlobalTheory.DetInv


