-- Prove2me | Definitions.hex_a9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantInducedRepEquivProduct
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantInducedRepEquivProduct
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:02:27.842421+00:00
-- url     : https://prove2.me/theorems/a935908c-a0d0-5926-9290-e87767d8bc17
-- title:
--   Determinant Induced Rep Equiv Product
-- statement:
--   Definitions and structural lemmas for Determinant Induced Rep Equiv Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantInducedRepEquivProduct.lean

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_57.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacter
import Definitions.hex_b3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedCharIntertwiningUnif
import Definitions.hex_4d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairInducedEquivProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
noncomputable section
namespace GlobalTheory.DetIndProd
open GlobalTheory.ThK.MidJac GlobalTheory.RankFibre GlobalTheory.DetIndScal
end GlobalTheory.DetIndProd


