-- Prove2me | Definitions.hex_bb.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnProductTransitionMatrices
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnProductTransitionMatrices
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:58:00.083864+00:00
-- url     : https://prove2.me/theorems/bb44043e-85ff-5a26-bcb7-a22a2c144a9c
-- title:
--   Column Product Transition Matrices
-- statement:
--   Definitions and structural lemmas for Column Product Transition Matrices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColumnProductTransitionMatrices.lean

import Mathlib
import Definitions.hex_42.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualWeylEqSpanColProd
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace GlobalTheory.WeylDualData
open Formalism.BasicNotions Formalism.L2.DIV
end GlobalTheory.WeylDualData


