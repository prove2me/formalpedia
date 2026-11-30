-- Prove2me | Definitions.hex_71.hex_96.Def_Nikodym_Definition
-- name    : Nikodym_Definition
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T11:33:29.609109+00:00
-- url     : https://prove2.me/theorems/7196e3d7-9c72-5c1e-9306-ad2abe569d2e
-- title:
--   Definition
-- statement:
--   Definitions and structural lemmas for Definition, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Definition.lean

import Mathlib
set_option autoImplicit true
namespace Nikodym
def IsNikodym {F : Type*} [Field F] [Fintype F] {n : ℕ} (S : Finset (Fin n → F)) : Prop :=
  ∀ x, ∃ v, v ≠ 0 ∧ ∀ t : F, t ≠ 0 → x + t • v ∈ S
end Nikodym


