-- Prove2me | solution 1 for PaddedDescent.F.SideF.lamNext_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:28:29.235798+00:00
-- url     : https://prove2.me/submissions/e132152b-b763-46d8-9007-4112264521f9

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_60.hex_bf.Def_PaddedDescent_F_RebalG
import Definitions.hex_1e.hex_e9.Def_PaddedDescent_F_Price
import Definitions.hex_86.hex_dc.Def_StepMachines_Prog_SidePresents
import Definitions.hex_c1.hex_21.Def_NetworkStatements
import Mathlib.Algebra.Polynomial.Coeff
import Definitions.hex_da.hex_75.Def_PaddedDescent_F_SideF
import Theorems.hex_16.hex_dc.Thm_PaddedDescent_F_SideF_Ubar_mono
import Theorems.hex_5a.hex_03.Thm_PaddedDescent_F_SideF_capM_mono

set_option autoImplicit false
section
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.SideF
open Groundwork Groundwork.Prog Groundwork.Grid Finset
namespace PaddedDescent.F.SideF
theorem _root_.solution {K g a b : ℕ} (h : a ≤ b) : lamNext K g a ≤ lamNext K g b := by
  unfold lamNext
  exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.add_le_add (Nat.mul_le_mul_left _ (Ubar_mono h))
    (Nat.mul_le_mul_left _ (capM_mono h)))) 1
end PaddedDescent.F.SideF
