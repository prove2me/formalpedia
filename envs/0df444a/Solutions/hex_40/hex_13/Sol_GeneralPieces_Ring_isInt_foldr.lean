-- Prove2me | solution 1 for GeneralPieces.Ring.isInt_foldr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T22:41:33.28029+00:00
-- url     : https://prove2.me/submissions/29852978-a9db-446a-82df-a41d00da4d41

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ee.hex_0b.Def_GeneralPieces_Ring_OpFacts
import Definitions.hex_19.hex_a4.Def_GeneralPieces_Ring_Op
import Theorems.hex_de.hex_b0.Thm_GeneralPieces_Ring_isInt_nabla

set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.Ring
open AppHalfPieces MvPolynomial Finset
namespace GeneralPieces.Ring
theorem _root_.solution {f : V} (hf : IsInt f) (l : List ℤ) : IsInt (l.foldr AppHalfPieces.nabla f) := by
  induction l with
  | nil => exact hf
  | cons k l ih => exact isInt_nabla ih k
end GeneralPieces.Ring
