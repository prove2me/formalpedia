-- Prove2me | Definitions.hex_3d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiDeterminantRankProperty
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiDeterminantRankProperty
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:46:12.963737+00:00
-- url     : https://prove2.me/theorems/3df831ec-5ab2-50fb-8577-50930084c5ae
-- title:
--   Psi Determinant Rank Property
-- statement:
--   Definitions and structural lemmas for Psi Determinant Rank Property, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiDeterminantRankProperty.lean

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_17.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTensorExists
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTiltAutomorphismTransportStatement
import Definitions.hex_94.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XiMuAssociatedOfPrimitiveRootsStatement
import Definitions.hex_ca.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantOrdersIndependentOfRootStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
namespace GlobalTheory.DetInv
end GlobalTheory.DetInv


