-- Prove2me | Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
-- name    : Nikodym_LowerBound_Hilbert_Shadow
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T11:33:29.522966+00:00
-- url     : https://prove2.me/theorems/f71603eb-35a4-58ac-8742-9c6ce7f7b975
-- title:
--   Shadow
-- statement:
--   Definitions and structural lemmas for Shadow, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Shadow.lean

import Mathlib
set_option autoImplicit true
namespace Nikodym.LowerBound
open Finset Function
variable {N : ℕ}
noncomputable def layer (S : Set (Fin N → ℕ)) (t : ℕ) : Finset (Fin N → ℕ) := by
  classical exact (Nat.antidiagonalTuple N t).filter (· ∈ S)
noncomputable def layerCard (S : Set (Fin N → ℕ)) (t : ℕ) : ℕ := (layer S t).card
def parent (γ : Fin N → ℕ) (i : Fin N) : Fin N → ℕ :=
  update γ i (γ i - 1)
noncomputable def outgoing (S : Set (Fin N → ℕ)) (t : ℕ) :
    Finset ((Fin N → ℕ) × Fin N) :=
  layer S t ×ˢ univ
noncomputable def incoming (S : Set (Fin N → ℕ)) (t : ℕ) :
    Finset ((Fin N → ℕ) × Fin N) := by
  classical exact (layer S (t + 1) ×ˢ univ).filter fun p ↦ 1 ≤ p.1 p.2
def toParent (p : (Fin N → ℕ) × Fin N) : (Fin N → ℕ) × Fin N :=
  (parent p.1 p.2, p.2)
end Nikodym.LowerBound


