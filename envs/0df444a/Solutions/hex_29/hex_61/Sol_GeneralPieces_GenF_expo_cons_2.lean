-- Prove2me | solution 2 for GeneralPieces.GenF.expo_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:33:21.729619+00:00
-- url     : https://prove2.me/submissions/076a8b2d-3bc6-428c-9486-e5bf6f193e59

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_51.hex_23.Def_GeneralPieces_GenF_Coeff
import Definitions.hex_dc.hex_2f.Def_GeneralPieces_GenF_Borel
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.GenF
open Finset MvPowerSeries
variable {Y R : Type} [CommRing R]
theorem solution (i : Y) (L : List Y) : expo (i :: L) = Finsupp.single i 1 + expo L := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
