-- Prove2me | solution 1 for Immanant2QuotientRG.w4_mu211_even_all_s_ge_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:16:36.134538+00:00
-- url     : https://prove2.me/submissions/2265eae9-e14e-448f-b251-c22d75abe015

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX
import Theorems.hex_c7.hex_a9.Thm_Immanant2QuotientRG_evalPoly_pos_of_pos_head
import Theorems.hex_c5.hex_b0.Thm_Immanant2QuotientRG_evalPoly_shift

open Immanant2QuotientRG

theorem solution (t : Nat) :
    let s : Int := 4 + (t : Int)
    0 < s - 3 ∧ 0 < 2 * s - 1 ∧ 0 < 2 * s + 3 ∧
    0 < evalPoly k_even_w4 s := by
  dsimp only
  have hshift : polyShift k_even_w4 4 = k_even_w4_shifted := by decide
  have hpos : 0 < evalPoly k_even_w4 (4 + (t : Int)) := by
    rw [← evalPoly_shift, hshift]
    exact evalPoly_pos_of_pos_head 2074346560
      [2697039488, 1509594848, 479883112, 96700249, 13118105,
       1272122, 109582, 13021, 1661, 128, 4]
      (by decide) (by decide) t
  exact ⟨by omega, by omega, by omega, hpos⟩
