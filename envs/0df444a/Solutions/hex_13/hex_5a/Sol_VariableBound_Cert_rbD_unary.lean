-- Prove2me | solution 1 for VariableBound.Cert.rbD_unary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:33:26.924693+00:00
-- url     : https://prove2.me/submissions/2a128588-f17b-4478-af48-8a91a683c7d1

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_eb.hex_90.Def_VariableBound_Params_Defs
import Definitions.hex_07.hex_30.Def_ClauseBound_ParityChecks_CertLib
import Definitions.hex_81.hex_52.Def_VariableBound_Params_Cert
import Theorems.hex_5f.hex_74.Thm_VariableBound_Cert_filter_range_polyT
import Theorems.hex_44.hex_7e.Thm_ClauseBound_Alg_CertGridG_unary_min_right
import Theorems.hex_45.hex_29.Thm_ClauseBound_ParityChecks_CertLib_QU_comp
import Theorems.hex_f2.hex_94.Thm_ClauseBound_ParityChecks_CertLib_unary_min_right
import Theorems.hex_bf.hex_45.Thm_Groundwork_PB_add
import Theorems.hex_31.hex_55.Thm_Groundwork_PB_comp
import Theorems.hex_ad.hex_bc.Thm_Groundwork_PB_const
import Theorems.hex_27.hex_57.Thm_Groundwork_PB_mul
import Theorems.hex_e1.hex_e4.Thm_Groundwork_PolyT_comp
import Theorems.hex_2e.hex_bb.Thm_Groundwork_PolyT_const
import Theorems.hex_09.hex_31.Thm_Groundwork_PolyT_fst
import Theorems.hex_aa.hex_43.Thm_Groundwork_PolyT_mul
import Theorems.hex_20.hex_b8.Thm_Groundwork_PolyT_pow_unary
import Theorems.hex_f6.hex_28.Thm_Groundwork_PolyT_snd
import Theorems.hex_db.hex_bb.Thm_Groundwork_PolyT_two_pow
import Theorems.hex_65.hex_c4.Thm_Groundwork_Unary_add
import Theorems.hex_62.hex_b5.Thm_Groundwork_Unary_comp
import Theorems.hex_76.hex_03.Thm_Groundwork_Unary_const
import Theorems.hex_72.hex_aa.Thm_Groundwork_Unary_mul
import Theorems.hex_dc.hex_f5.Thm_Groundwork_Unary_of_length
import Theorems.hex_56.hex_9f.Thm_P2M_Groundwork_PB_id__8af0b594aff4
import Theorems.hex_fa.hex_04.Thm_P2M_Groundwork_PolyT_id__1c5d0f44cc8f
attribute [local fun_prop] Groundwork.PolyT.comp
attribute [local fun_prop] Groundwork.PolyT.const
attribute [local fun_prop] Groundwork.PolyT.fst
attribute [local fun_prop] Groundwork.PolyT.mul
attribute [local fun_prop] Groundwork.PolyT.snd
attribute [local fun_prop] P2M_Groundwork_PolyT_id__1c5d0f44cc8f



set_option autoImplicit false
section
section
open VariableBound
open Groundwork AppVariables PaddedDescent.F ClauseBound.ParityChecks.CertLib
open VariableBound.Cert
variable {α : Type} [Enc α]
namespace VariableBound.Cert
theorem _root_.solution {β : α → ℕ} (hβ : Unary β) : Unary fun x => rbD (β x) := by
  have hN : Unary fun x => 3 * β x + 2 := ((Unary.const 3).mul hβ).add (Unary.const 2)
  have hmin : Unary fun p : α × ℕ => min p.2 (3 * β p.1 + 2) := unary_min_right PolyT.id'.snd (hN.comp PolyT.id'.fst)
  exact Unary.of_length (filter_range_polyT (f := fun x j => decide (¬ 3 ^ j * 2 ^ β x < 4 ^ j)) hN
    (PolyT.decide_not (PolyT.decide_lt ((PolyT.pow_unary (PolyT.const 3) hmin).mul (PolyT.two_pow (hβ.comp PolyT.id'.fst))) (PolyT.pow_unary (PolyT.const 4) hmin))))
end VariableBound.Cert
