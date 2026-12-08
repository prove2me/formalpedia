-- Prove2me | solution 3 for GeneralPieces.GenF.coeff_dsum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:24:55.212181+00:00
-- url     : https://prove2.me/submissions/a8671d6b-eca6-42fa-baa1-0fa75d2a99d8

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_2c.hex_11.Def_GeneralPieces_GenF_Exp
import Mathlib.Algebra.MvPolynomial.Derivation
import Definitions.hex_39.hex_db.Def_GeneralPieces_GenF_Taylor
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.GenF
open Finset MvPowerSeries
variable {X A : Type} [CommRing A] [Algebra ℚ A]
theorem solution (D : X → Derivation ℚ A A) (f : MvPowerSeries X A) (α : X →₀ ℕ) :
    coeff α (dsum D f) = ∑ i ∈ α.support, D i (coeff (α - Finsupp.single i 1) f) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold coeff; try unfold dsum; try unfold support; first | rfl | omega | ring | norm_num | simp_all | grind)
