-- Prove2me | solution 1 for GeneralPieces.ThmHalfPieces.row_A
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T23:39:19.776889+00:00
-- url     : https://prove2.me/submissions/891c07cc-dc86-4f00-8f4c-22307e249963

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_82.hex_0a.Def_GeneralPieces_Ring_Bits
import Definitions.hex_f6.hex_b4.Def_ClauseBound_Boson_Final
import Definitions.hex_5c.hex_51.Def_GeneralPieces_Ring_ThmHalfPieces
import Theorems.hex_27.hex_de.Thm_GeneralPieces_ThmHalfPieces_abs_fa_le
import Theorems.hex_16.hex_cd.Thm_GeneralPieces_ThmHalfPieces_abs_fb_le
import Theorems.hex_f9.hex_0a.Thm_GeneralPieces_ThmHalfPieces_A_row
import Theorems.hex_54.hex_06.Thm_GeneralPieces_ThmHalfPieces_wt_map
import Theorems.hex_9b.hex_9a.Thm_ClauseBound_Boson_Half_factors
import Theorems.hex_64.hex_94.Thm_GeneralPieces_Lex_IsMu_wt


set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.ThmHalfPieces
open AppHalfPieces Finset GeneralPieces.Ring GeneralPieces.Sizes GeneralPieces.Lex
variable {lam h : ℕ} {mu : Pieces.Bits lam → Ptn}
namespace GeneralPieces.ThmHalfPieces
theorem _root_.solution (hP : PieceFacts) (hmu : IsMu lam h mu) (hh : 1 ≤ h) {s : ℤ} (hs : |s| ≤ 2 * (h : ℤ)) :
    Pieces.FactorsThrough (Pieces.rowwise ((fam h mu).A s)) ((fam h mu).crow s) (2 ^ ClauseBound.Boson.big h) :=
  ClauseBound.Boson.Half.factors (h := h) (Pieces.rowwise ((fam h mu).A s)) (fun i => s + i)
    (fun i τ z => fa h i (s - h + i) (mu z.1) (τ.map Nat.toPNat') (mu z.2))
    (fun i τ z' => fb (h - s - i) (mu z'.2) (mu z'.1) (τ.map Nat.toPNat'))
    (fun z z' => A_row hP hmu hh s z.1 z.2 z'.1 z'.2)
    (fun i hi τ hτ z => abs_fa_le hP hh i (IsMu.wt hmu z.1) _
      (by have := wt_map hτ; have := abs_le.1 hs; have := mem_range.1 hi; omega) (by rw [IsMu.wt hmu]; omega))
    (fun i hi τ hτ z' => abs_fb_le hP hh (IsMu.wt hmu z'.2) _ (by rw [IsMu.wt hmu]; omega)
      (by have := wt_map hτ; have := abs_le.1 hs; have := mem_range.1 hi; omega))
end GeneralPieces.ThmHalfPieces
