-- Prove2me | Definitions.hex_5e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicPiIsOfFinOrder
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicPiIsOfFinOrder
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T16:54:19.38879+00:00
-- url     : https://prove2.me/theorems/5e9224e0-50d9-455c-9da7-dca2144bfeea
-- title:
--   Pic Pi Is Of Fin Order
-- statement:
--   Definitions and structural lemmas for Pic Pi Is Of Fin Order, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicPiIsOfFinOrder.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
namespace GlobalTheory
namespace PicPi
variable {ι : Type} {R : ι → Type} [∀ i, CommRing (R i)] [DecidableEq ι]
variable [Fintype ι]
end PicPi
end GlobalTheory


