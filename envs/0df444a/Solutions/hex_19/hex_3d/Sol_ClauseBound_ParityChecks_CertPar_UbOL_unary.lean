-- Prove2me | solution 1 for ClauseBound.ParityChecks.CertPar.UbOL_unary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:35:36.627881+00:00
-- url     : https://prove2.me/submissions/0cd7369d-9df2-4c71-b24a-a4a9cea78543

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_5f.hex_a9.Def_ClauseBound_ParityChecks_ProgDefs
import Definitions.hex_07.hex_30.Def_ClauseBound_ParityChecks_CertLib
import Definitions.hex_d4.hex_50.Def_PaddedDescent_F_CertMark
import Definitions.hex_27.hex_20.Def_ClauseBound_ParityChecks_CertPar
import Theorems.hex_d5.hex_61.Thm_ClauseBound_ParityChecks_CertPar_bitOL_unary
import Theorems.hex_d1.hex_0e.Thm_ClauseBound_ParityChecks_CertPar_Ub_unary
import Theorems.hex_59.hex_ec.Thm_ClauseBound_ParityChecks_CertPar_g_unary
import Theorems.hex_ad.hex_bc.Thm_Groundwork_PB_const
import Theorems.hex_27.hex_57.Thm_Groundwork_PB_mul
import Theorems.hex_2e.hex_bb.Thm_Groundwork_PolyT_const
import Theorems.hex_aa.hex_43.Thm_Groundwork_PolyT_mul
import Theorems.hex_76.hex_03.Thm_Groundwork_Unary_const
import Theorems.hex_72.hex_aa.Thm_Groundwork_Unary_mul
attribute [local fun_prop] Groundwork.PolyT.const
attribute [local fun_prop] Groundwork.PolyT.mul



set_option autoImplicit false
section
section
open ClauseBound ClauseBound.ParityChecks ClauseBound.ParityChecks.CertPar
open Groundwork PaddedDescent.F ClauseBound.ParityChecks.CertLib
variable {α : Type} [Enc α]
namespace ClauseBound.ParityChecks.CertPar
theorem _root_.solution (k : ℕ) {K n Δ : α → ℕ} (hK : Unary K) (hn : Unary n) (hΔ : Unary Δ) : Unary fun x => UbOL k (K x) (n x) (Δ x) :=
  Ub_unary (k + 1) (g_unary hK) ((Unary.const 7).mul hn) ((Unary.const 11).mul hn) (bitOL_unary hΔ) (Unary.const 3)
end ClauseBound.ParityChecks.CertPar
