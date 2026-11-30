-- Prove2me | Definitions.hex_1d.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiDeterminantEigenProperty
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiDeterminantEigenProperty
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T11:59:20.75822+00:00
-- url     : https://prove2.me/theorems/1dcb68d8-824d-583c-8bee-01790cb905f7
-- title:
--   Psi Determinant Eigen Property
-- statement:
--   Definitions and structural lemmas for Psi Determinant Eigen Property, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiDeterminantEigenProperty.lean

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_9b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiDeterminantOrdersPropertyStatement
import Definitions.hex_7e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeadMulUnique
import Definitions.hex_bd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfElementThetaCompatibleStatement
import Definitions.hex_17.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTensorExists
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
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


