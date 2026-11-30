-- Prove2me | Definitions.hex_6b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOneTorusClassNumberBoundProof
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOneTorusClassNumberBoundProof
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T16:02:37.847725+00:00
-- url     : https://prove2.me/theorems/6b8dd855-7f62-58c9-85aa-72d081289479
-- title:
--   Norm One Torus Class Number Bound Proof
-- statement:
--   Definitions and structural lemmas for Norm One Torus Class Number Bound Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOneTorusClassNumberBoundProof.lean

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_04.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleQuadraticExistsUnitEqMulSg
import Definitions.hex_dc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisAutMemAdelicCompletionIntegral
import Definitions.hex_7c.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerAddNsmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct
namespace GlobalTheory.UCls
end GlobalTheory.UCls


