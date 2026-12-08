-- Prove2me | solution 3 for GeneralPieces.GenF.Normal.pderiv_rat_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:55:06.897437+00:00
-- url     : https://prove2.me/submissions/1b11e492-0291-4f0b-8e92-4c7d71624bdb

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_76.hex_0a.Def_GeneralPieces_GenF_DDComm
import Definitions.hex_4a.hex_4e.Def_GeneralPieces_GenF_NormalL
import Definitions.hex_ec.hex_dc.Def_GeneralPieces_GenF_Normal
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.GenF
open GeneralPieces.Series ClauseBound.Boson LaurentPolynomial
variable {Y A : Type} [CommRing A] [Algebra ℚ A]
theorem solution (i : Y) (q : ℚ) (f : MvPowerSeries Y A) : MvPowerSeries.pderiv A i (q • f) = q • MvPowerSeries.pderiv A i f := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold MvPowerSeries.pderiv; first | rfl | ring | abel | norm_num | simp_all | grind)
