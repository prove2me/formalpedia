-- Prove2me | Definitions.hex_a1.hex_26.Def_Nikodym_MultiQuadratic_Norm
-- name    : Nikodym_MultiQuadratic_Norm
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T05:59:00.775658+00:00
-- url     : https://prove2.me/theorems/a1265e21-01da-5b3e-8cd6-7711d67f0cb3
-- title:
--   Norm
-- statement:
--   Definitions and structural lemmas for Norm, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Norm.lean

import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
set_option autoImplicit true
open Finset
namespace Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}
def nm (r : Fin m → ℕ) (x : Order r) : Order r :=
  ∏ ε : Fin m → ℤˣ, conj r ε x
def normInt (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (x : Order r) : ℤ :=
  (monoBasis hr1 hsq hcop).repr (nm r x) ∅
end
end Nikodym.MultiQuad


