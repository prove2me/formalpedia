-- Prove2me | Definitions.hex_ef.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenbasisPsiInfinitePlaceDistinctRoots
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenbasisPsiInfinitePlaceDistinctRoots
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:04:36.316516+00:00
-- url     : https://prove2.me/theorems/ef3fb540-ce01-5520-841e-20516cd2d70b
-- title:
--   Exists Eigenbasis Psi Infinite Place Distinct Roots
-- statement:
--   Definitions and structural lemmas for Exists Eigenbasis Psi Infinite Place Distinct Roots, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEigenbasisPsiInfinitePlaceDistinctRoots.lean

import Mathlib
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_74.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixDiagonalizableOfCharpolyEqProdDistinct
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardRootsMapPol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount Polynomial
open scoped TensorProduct Classical
namespace GlobalTheory.LKMid
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.LKMid


