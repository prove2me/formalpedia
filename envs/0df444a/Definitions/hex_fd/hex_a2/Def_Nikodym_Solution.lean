-- Prove2me | Definitions.hex_fd.hex_a2.Def_Nikodym_Solution
-- name    : Nikodym_Solution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T08:23:25.735564+00:00
-- url     : https://prove2.me/theorems/fda27f6c-1a7f-51c9-9a6e-b8af8d742706
-- title:
--   Solution
-- statement:
--   Definitions and structural lemmas for Solution, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Solution.lean

import Definitions.hex_f1.hex_5e.Def_Nikodym_Main
import Theorems.hex_31.hex_94.Thm_Nikodym_card_compl_pow_mul_card_le
import Theorems.hex_9b.hex_d5.Thm_Nikodym_card_ge_pow_sub
import Theorems.hex_d8.hex_cf.Thm_Nikodym_exists_isNikodym_card_le

set_option autoImplicit true
namespace Nikodym
example {F : Type*} [Field F] [Fintype F] {d : ℕ} (hd : 2 ≤ d) (N : Finset (Fin d → F))
    (hN : IsNikodym N) :
    (Fintype.card F ^ d - N.card) ^ 2 ^ (d - 1) * Fintype.card F ≤
      (8 * d ^ 2 + 1) ^ 2 ^ (d - 1) * Fintype.card F ^ (d * 2 ^ (d - 1)) :=
  card_compl_pow_mul_card_le hd N hN
example {F : Type*} [Field F] [Fintype F] {d : ℕ} (hd : 2 ≤ d) (N : Finset (Fin d → F))
    (hN : IsNikodym N) :
    (Fintype.card F : ℝ) ^ d -
        (8 * d ^ 2 + 1) * (Fintype.card F : ℝ) ^ ((d : ℝ) - 2 ^ (1 - (d : ℝ))) ≤
      N.card :=
  card_ge_pow_sub hd N hN
example {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F],
      (Fintype.card F).Prime → q₀ ≤ Fintype.card F →
        ∃ N : Finset (Fin d → F), IsNikodym N ∧
          (N.card : ℝ) ≤ (Fintype.card F : ℝ) ^ d -
            (Fintype.card F : ℝ) ^ ((d : ℝ) - 2 ^ (1 - (d : ℝ)) - ε) :=
  exists_isNikodym_card_le hd hε
end Nikodym


