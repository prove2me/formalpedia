-- Prove2me | Definitions.hex_a1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantProductOrders
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantProductOrders
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:42:12.156105+00:00
-- url     : https://prove2.me/theorems/a1d0ce51-b156-5521-befa-a0a10ca94546
-- title:
--   Dvr Determinant Product Orders
-- statement:
--   Definitions and structural lemmas for Dvr Determinant Product Orders, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrDeterminantProductOrders.lean

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
noncomputable section
namespace GlobalTheory.ShiftBasis
section Lat
variable {O : Type} [CommRing O] (C : Type) [Field C] [Algebra O C] {Λ : Type} [CommRing Λ] {h : ℕ}
end Lat
section Wedge
variable (C : Type) [Field C]
end Wedge
end GlobalTheory.ShiftBasis


