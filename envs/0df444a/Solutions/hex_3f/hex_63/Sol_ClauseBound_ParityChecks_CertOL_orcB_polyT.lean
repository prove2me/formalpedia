-- Prove2me | solution 1 for ClauseBound.ParityChecks.CertOL.orcB_polyT
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T06:48:41.238046+00:00
-- url     : https://prove2.me/submissions/bd8accd3-3a4b-41a6-bc0f-9de0a05b23ef

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_27.hex_20.Def_ClauseBound_ParityChecks_CertPar
import Definitions.hex_a5.hex_a1.Def_ClauseBound_ParityChecks_CertNum
import Definitions.hex_eb.hex_82.Def_ClauseBound_TopN_Cert
import Definitions.hex_75.hex_db.Def_ClauseBound_ParityChecks_CertOL
import Theorems.hex_d8.hex_3d.Thm_ClauseBound_ParityChecks_CertOL_incL_polyT
import Theorems.hex_ee.hex_17.Thm_ClauseBound_ParityChecks_CertOL_evW_polyT
import Theorems.hex_8a.hex_2e.Thm_ClauseBound_ParityChecks_CertLib_div_two_pow_polyT
import Theorems.hex_be.hex_5f.Thm_ClauseBound_ParityChecks_CertPar_capM_unary
import Theorems.hex_bf.hex_45.Thm_Groundwork_PB_add
import Theorems.hex_ad.hex_bc.Thm_Groundwork_PB_const
import Theorems.hex_2e.hex_bb.Thm_Groundwork_PolyT_const
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_65.hex_c4.Thm_Groundwork_Unary_add
import Theorems.hex_76.hex_03.Thm_Groundwork_Unary_const
import Theorems.hex_dc.hex_f5.Thm_Groundwork_Unary_of_length
import Theorems.hex_60.hex_ff.Thm_Groundwork_Unary_poly
import Theorems.hex_f7.hex_fc.Thm_P2M_Groundwork_PolyT_cons__3a60f43a3b86
import Theorems.hex_bc.hex_52.Thm_PaddedDescent_F_CertGrid_capM_unary
attribute [local fun_prop] Groundwork.PolyT.const
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local fun_prop] P2M_Groundwork_PolyT_cons__3a60f43a3b86



set_option autoImplicit false
section
section
open ClauseBound ClauseBound.ParityChecks ClauseBound.ParityChecks.CertOL
open Groundwork Groundwork.Prog PaddedDescent.F PaddedDescent.F.Mark ClauseBound.Alg ClauseBound.TopN ClauseBound.TopN.EvalW ClauseBound.ParityChecks.CertLib ClauseBound.ParityChecks.CertPar
variable {α : Type} [Enc α]
variable {Idx : Type} [Enc Idx] {S : Solver Idx}
variable (G : Given S) (k : ℕ) {pad : α → U} {i : α → Idx} {n Δ : α → ℕ} {q : α → Par} (hc : CU pad i n Δ q)
include G hc
namespace ClauseBound.ParityChecks.CertOL
theorem _root_.solution {ψ : α → Fml} {Ls : α → List Chk} {cur : α → Chk} {e j : α → ℕ} (hψ : PolyT ψ) (hL : PolyT Ls) (hcur : PolyT cur) (he : PolyT e) (hj : PolyT j) :
    PolyT fun x => orcB S k (pad x) (i x) (n x) (Δ x) (q x) (ψ x) (Ls x) (cur x) (e x) (j x) := by
  have hnb : PolyT fun x => (q x).nb + 1 := PolyT.add hc.q.nb.poly (PolyT.const 1)
  have hlen : Unary fun x => (Ls x).length := Unary.of_length hL
  unfold orcB
  exact div_two_pow_polyT (evW_polyT G k hc (PolyT.const [1, -2, 1]) (PolyT.cons' hnb (PolyT.cons' (PolyT.const 0) (PolyT.cons' hj (PolyT.const []))))
    (PolyT.cons' hnb (PolyT.cons' (capM_unary hc.q).poly (PolyT.cons' hj (PolyT.const []))))
    (PolyT.cons' hψ (PolyT.cons' (incL_polyT hc.n.poly hψ (PolyT.append hL (PolyT.cons' hcur (PolyT.const []))) hlen)
      (PolyT.cons' (PolyT.drop he hψ) (PolyT.const []))))) hc.q.r
end ClauseBound.ParityChecks.CertOL
