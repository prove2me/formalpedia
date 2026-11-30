-- Prove2me | Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
-- name    : Nikodym_Construction_Parameters
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:43:47.249094+00:00
-- url     : https://prove2.me/theorems/7739b671-65ae-5416-9c94-61963f009ef8
-- title:
--   Parameters
-- statement:
--   Definitions and structural lemmas for Parameters, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean

import Mathlib
set_option autoImplicit true
noncomputable section
open Finset Real
namespace Nikodym
namespace Params
variable (n q : ℕ)
def M : ℕ := ⌊(q : ℝ) ^ (1 / (n : ℝ))⌋₊
def Q (i : ℕ) : ℕ := ⌊(q : ℝ) ^ (1 / ((n : ℝ) * 2 ^ i))⌋₊
def D (i : ℕ) : ℕ := ∏ j ∈ Ico 1 i, Q n q j
variable {n q}
end Params
end Nikodym


