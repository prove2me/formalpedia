-- Prove2me | solution 2 for PaddedDescent.F.CertTop.tauOf_unary
-- status  : ACCEPTED   (prove)
-- author  : @nonlocally
-- created : 2026-11-05T18:20:57.033343+00:00
-- url     : https://prove2.me/submissions/17e3ba91-21a9-4da4-89ff-120b0952f7f2

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Definitions.hex_97.hex_92.Def_PaddedDescent_F_CertSparsify
import Definitions.hex_b5.hex_df.Def_ToTuring_Poly_Sat
import Definitions.hex_14.hex_63.Def_PaddedDescent_F_CertTop
import Theorems.hex_c4.hex_f7.Thm_PaddedDescent_F_CertTop_two_pow_lin_unary

set_option autoImplicit false
section
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.CertTop
open Groundwork Groundwork.Prog Groundwork.Prog.Count Groundwork.Sparsify
open WidthK (theta)
open WidthK.Prog (stepK)
variable {α : Type} [Enc α]

theorem solution {n : α → ℕ} (hn : Unary n) : Unary fun x => tauOf (sOf (n x)) := by
  unfold tauOf
  exact two_pow_lin_unary 4 17 hn
