-- Prove2me | solution 1 for RecursionToBound.plan_polyT
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:34:58.343688+00:00
-- url     : https://prove2.me/submissions/fecc9771-0331-4ebe-a35d-bcf2bbb8f590

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_4d.hex_c8.Def_RecursionToBound_Cert_Thresholds
import Definitions.hex_bb.hex_a8.Def_VariableBound_Cert_Top
import Definitions.hex_fa.hex_0f.Def_VariableBound_Net_CertEv
import Definitions.hex_4b.hex_5b.Def_UniformInK_Cert_Top
import Definitions.hex_eb.hex_82.Def_ClauseBound_TopN_Cert
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_16.hex_be.Def_PaddedDescent_F_CertEval
import Definitions.hex_99.hex_c7.Def_ToTuring_Poly_NetFun
import Definitions.hex_e4.hex_6f.Def_RecursionToBound_Cert_Exponent
import Theorems.hex_d0.hex_95.Thm_RecursionToBound_planAt_polyT
import Theorems.hex_c7.hex_14.Thm_RecursionToBound_nU_unary
import Theorems.hex_bb.hex_33.Thm_RecursionToBound_widthCut_unary
import Theorems.hex_b8.hex_d5.Thm_RecursionToBound_idxU_polyT
import Theorems.hex_7c.hex_ce.Thm_RecursionToBound_numU_polyT

set_option autoImplicit false
section
section
open RecursionToBound
open Groundwork Groundwork.Prog PaddedDescent PaddedDescent.F PaddedDescent.F.CertEval CountKSatRate ClauseBound.Alg ClauseBound.TopN ClauseBound.TopN.Cert ClauseBound.ParityChecks UniformInK UniformInK.CertTop VariableBound VariableBound.Net VariableBound.Net.CertEv VariableBound.CertTop SparsificationLemma
variable {α : Type} [Enc α]
variable {Idx : Type} [Enc Idx] (S : Solver Idx)
namespace RecursionToBound
theorem _root_.solution (hP : S.Poly) (n₁ : ℕ) {pick : U → U × Idx} {num : U × U → ℕ × ℕ} (hpick : PolyT pick) (hnum : PolyT num) : PolyT (plan S n₁ pick num) :=
  planAt_polyT S hP n₁ widthCut_unary nU_unary (idxU_polyT hpick) (numU_polyT S hP hpick hnum)
end RecursionToBound
