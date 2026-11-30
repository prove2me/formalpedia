-- Prove2me | Definitions.hex_5f.hex_7c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HookProd
-- name    : Formalism_SharpRestriction_Divisibility_HookProducts_HookProd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T17:37:33.507503+00:00
-- url     : https://prove2.me/theorems/5f7c4fa0-6a7b-5a7b-b2fe-bc2d7a438db8
-- title:
--   Hook Prod
-- statement:
--   Definitions and structural lemmas for Hook Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/HookProd.lean

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.MainNotions.DIV.HookProducts
namespace HookLengthProduct
open Finset
def K (n : ℕ) (a : ℕ → ℕ) (c : ℕ) : ℕ := ((range n).filter (fun l => c < a l)).card
def E (n : ℕ) (a : ℕ → ℕ) : ℕ :=
  ∏ i ∈ range n, ∏ c ∈ range (a i), ((a i - c) + (K n a c - i) - 1)
def D (n : ℕ) (a : ℕ → ℕ) : ℕ :=
  ∏ i ∈ range n, ∏ l ∈ Ioo i n, (a i + l - a l - i)
def F (n : ℕ) (a : ℕ → ℕ) : ℕ := ∏ i ∈ range n, (a i + n - 1 - i).factorial
end HookLengthProduct
end Formalism.MainNotions.DIV.HookProducts


