-- Prove2me | Definitions.hex_79.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TriangularProducts
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TriangularProducts
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T03:51:41.834069+00:00
-- url     : https://prove2.me/theorems/7960298f-93e0-476c-a50e-874d0fa9b84c
-- title:
--   Triangular Products
-- statement:
--   Definitions and structural lemmas for Triangular Products, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/TriangularProducts.lean

import Mathlib
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace Formalism.L2.SG.TriangularProducts
def bi : List ℕ → ℕ → ℕ
  | [], _ => 0
  | s :: S, p => if p < s then 0 else 1 + bi S (p - s)
def PS (S : List ℕ) : Finset (ℕ × ℕ) :=
  ((range S.sum) ×ˢ (range S.sum)).filter (fun q => q.1 < q.2 ∧ bi S q.1 = bi S q.2)
end Formalism.L2.SG.TriangularProducts
end


