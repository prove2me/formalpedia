-- Prove2me | solution 1 for Eight.Level.card_rectangles_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:11:56.223193+00:00
-- url     : https://prove2.me/submissions/b60b904a-99dc-4cae-a13b-8b78edad6bd8

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_76.hex_b4.Def_Eight_SecLevel_Grid
import Definitions.hex_f4.hex_b8.Def_Eight_Level_Defs
import Mathlib.Tactic
import Definitions.hex_1c.hex_46.Def_Eight_SecLevel_GridWords
import Theorems.hex_41.hex_c5.Thm_Paper_card_rectangles
import Theorems.hex_41.hex_e8.Thm_Paper_mem_rectangles


set_option autoImplicit false
section
section
open Eight Eight.Level
open Finset Groundwork Groundwork.Prog Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet
open Paper (Rectangle rectangles mem_rectangles FactorsThrough)
variable {g lam : ℕ}
namespace Eight.Level
theorem _root_.solution (g : ℕ) : #(rectangles g) = nRect g := Paper.card_rectangles g
end Eight.Level
