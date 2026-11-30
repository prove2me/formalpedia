-- Prove2me | solution 1 for Eight.ViaGrouping.levelProcs_keepsP
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:38:46.203786+00:00
-- url     : https://prove2.me/submissions/56d4d3f1-41a8-4d78-8d99-b3593de4e65d

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_73.hex_c4.Def_Eight_ViaGrouping_LevelDefs
import Definitions.hex_ef.hex_06.Def_Eight_ViaGrouping_Bridge
import Definitions.hex_99.hex_09.Def_Eight_Level_Cert
import Definitions.hex_57.hex_a2.Def_Eight_ViaGrouping_LevelCert
import Theorems.hex_eb.hex_da.Thm_Eight_Level_stNetKeeps_of
import Theorems.hex_ee.hex_25.Thm_Eight_ViaGrouping_keepsP_ofProcs
import Theorems.hex_31.hex_55.Thm_Groundwork_PB_comp
import Theorems.hex_ad.hex_bc.Thm_Groundwork_PB_const
import Theorems.hex_27.hex_57.Thm_Groundwork_PB_mul
import Theorems.hex_e1.hex_e4.Thm_Groundwork_PolyT_comp
import Theorems.hex_2e.hex_bb.Thm_Groundwork_PolyT_const
import Theorems.hex_09.hex_31.Thm_Groundwork_PolyT_fst
import Theorems.hex_aa.hex_43.Thm_Groundwork_PolyT_mul
import Theorems.hex_62.hex_b5.Thm_Groundwork_Unary_comp
import Theorems.hex_76.hex_03.Thm_Groundwork_Unary_const
import Theorems.hex_72.hex_aa.Thm_Groundwork_Unary_mul
import Theorems.hex_56.hex_9f.Thm_P2M_Groundwork_PB_id__8af0b594aff4
import Theorems.hex_fa.hex_04.Thm_P2M_Groundwork_PolyT_id__1c5d0f44cc8f
attribute [local fun_prop] Groundwork.PolyT.comp
attribute [local fun_prop] Groundwork.PolyT.const
attribute [local fun_prop] Groundwork.PolyT.fst
attribute [local fun_prop] Groundwork.PolyT.mul
attribute [local fun_prop] P2M_Groundwork_PolyT_id__1c5d0f44cc8f



set_option autoImplicit false
section
section
open Eight Eight.ViaGrouping
open Groundwork Groundwork.Prog Groundwork.Grid PaddedDescent.F ClauseBound.Alg Stepped Eight.SecNetworks Eight.Level
namespace Eight.ViaGrouping
theorem _root_.solution (h : Eight.StKeeps) (g : ℕ) (tr : Bool) {psi : ℕ → ℕ → PsiQ → ℤ} (hp : StPsiPoly psi) (C : Type) [HasSize C] [Enc C] [Carried C] (lam : C → ℕ)
    (R : Stepped (C × IQ) ℤ) (hl : Unary lam) (hR : Nonempty (IsPolyT R)) : KeepsP (levelProcs g tr psi lam R) :=
  keepsP_ofProcs (stNetKeeps_of h g tr C lam R hl hR) ((Unary.const (g ^ 3)).mul (hl.comp (h := fun c : C × ℕ => c.1) PolyT.id'.fst)) ⟨IsPolyT.ofFun (hp C lam hl)⟩
end Eight.ViaGrouping
