-- Prove2me | solution 1 for StepSparsify.stServesCal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T09:55:38.834789+00:00
-- url     : https://prove2.me/submissions/56080ec1-e5ef-4781-ba7a-e3498a30e9c6

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_15.hex_ac.Def_StepSparsify_Defs
import Definitions.hex_a5.hex_4c.Def_StepSparsify_CalNumbers
import Definitions.hex_52.hex_1f.Def_StepSparsify_CalLeaves
import Definitions.hex_30.hex_c5.Def_StepSparsify_CertThCal
import Definitions.hex_31.hex_e1.Def_SparsificationLemma_Cal_Thr
import Definitions.hex_3b.hex_ad.Def_SparsificationLemma_One
import Definitions.hex_54.hex_69.Def_SparsificationLemma_Side
import Definitions.hex_90.hex_12.Def_SparsificationLemma_Gen
import Definitions.hex_8a.hex_8d.Def_UniformInK_Cert_Sparsify
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_cc.hex_0c.Def_StepSparsify_CalServes
import Theorems.hex_0a.hex_25.Thm_StepSparsify_length_leaves_rootC
import Theorems.hex_bc.hex_a8.Thm_StepSparsify_polyT_stepCCal
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Theorems.hex_11.hex_b1.Thm_SparsificationLemma_Cal_stThrCal
import Theorems.hex_73.hex_b9.Thm_SparsificationLemma_stCountOfExactlyOne
import Theorems.hex_2d.hex_8b.Thm_SparsificationLemma_stExactlyOne
import Theorems.hex_0d.hex_9a.Thm_SparsificationLemma_stOutputsSame
import Theorems.hex_84.hex_b2.Thm_SparsificationLemma_stTreeG
import Theorems.hex_62.hex_fd.Thm_StepSparsify_stCalLeaves
import Theorems.hex_9a.hex_fa.Thm_StepSparsify_stCalNumbers


set_option autoImplicit false
section
section
open StepSparsify
open Finset Groundwork Groundwork.Sparsify WidthK.Prog CountKSat CountKSat.Poly PaddedDescent UniformInK UniformInK.CertSparsify SparsificationLemma
namespace StepSparsify
theorem _root_.solution (hT : StCertThCal) : StServesCal where
  tree := by
    intro k n s hk hs ψ hψ _
    obtain ⟨n1, n2, n3, -⟩ := stCalNumbers k s hk hs
    have hD := Nat.mul_le_mul_right n n3
    obtain ⟨-, c2, c3, c4⟩ := stTreeG stExactlyOne stCountOfExactlyOne stOutputsSame k (alphaS k s) n (bsumU (tauOf s) k * n) (thCal k s)
      (Cal.betaC (alphaS k s)) hk n2 (Cal.stThrCal (alphaS k s) k n1) hD ψ hψ
    exact ⟨(length_leaves_rootC _ _ _ _ _).le.trans (stCalLeaves k n s _ ψ hk hD hψ), c2, c3, c4⟩
  par := fun k s hk hs => (stCalNumbers k s hk hs).2.2.2
  cert := fun _ _ _ _ _ hk h2 hs hx => polyT_stepCCal hT hk h2 hs hx
end StepSparsify
