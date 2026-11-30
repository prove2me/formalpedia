-- Prove2me | solution 1 for GeneralPieces.GenF.toM_cL
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T22:53:52.441064+00:00
-- url     : https://prove2.me/submissions/18fe2a91-216a-485d-b50c-346943798e33

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_65.hex_6c.Def_GeneralPieces_GenF_Products
import Definitions.hex_0f.hex_65.Def_GeneralPieces_GenF_Bra
import Definitions.hex_4a.hex_4e.Def_GeneralPieces_GenF_NormalL
import Theorems.hex_f0.hex_a1.Thm_GeneralPieces_Series_cf_add
import Theorems.hex_5d.hex_db.Thm_GeneralPieces_Series_cf_neg
import Theorems.hex_c1.hex_de.Thm_GeneralPieces_Series_cf_smul
import Theorems.hex_3f.hex_52.Thm_GeneralPieces_Series_cf_sub
import Theorems.hex_50.hex_0d.Thm_GeneralPieces_Series_cf_zero
import Theorems.hex_17.hex_71.Thm_GeneralPieces_Series_toM_W
attribute [local simp] GeneralPieces.Series.cf_add
attribute [local simp] GeneralPieces.Series.cf_neg
attribute [local simp] GeneralPieces.Series.cf_smul
attribute [local simp] GeneralPieces.Series.cf_sub
attribute [local simp] GeneralPieces.Series.cf_zero



set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.GenF
open GeneralPieces.Series ClauseBound.Boson
namespace GeneralPieces.GenF
theorem _root_.solution (i : X) (r : ℤ) : toM (cL i r) = cS true i r := by
  rcases i with n | n <;> by_cases hn : n = 0 <;> simp [cS, cL, sel, z0, hn, toM_W]
end GeneralPieces.GenF
