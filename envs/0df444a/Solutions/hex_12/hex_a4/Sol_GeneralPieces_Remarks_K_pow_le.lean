-- Prove2me | solution 1 for GeneralPieces.Remarks.K_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:24:03.243907+00:00
-- url     : https://prove2.me/submissions/b7ac5eed-e06f-4dbd-b918-667e4da465cb

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_43.hex_74.Def_AppRunningTimeStatement
import Definitions.hex_1c.hex_9d.Def_GeneralPieces_Num_PartA
import Definitions.hex_72.hex_63.Def_GeneralPieces_Num_Asymptotic
import Definitions.hex_24.hex_92.Def_GeneralPieces_Rec_Rate
import Definitions.hex_fc.hex_65.Def_GeneralPieces_Num_Remarks
import Theorems.hex_96.hex_87.Thm_GeneralPieces_Remarks_K_le_Xi

set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.Remarks
open Finset Levels.Gen ClauseBound.Gen AppRunningTime
namespace GeneralPieces.Remarks
theorem _root_.solution (x₀ l lam B : ℕ) (hlam : 1 ≤ lam) : K x₀ l ^ g x₀ l ≤ (g x₀ l ^ 2 * (lam + B)) ^ g x₀ l :=
  Nat.pow_le_pow_left (K_le_Xi x₀ l lam B hlam) _
end GeneralPieces.Remarks
