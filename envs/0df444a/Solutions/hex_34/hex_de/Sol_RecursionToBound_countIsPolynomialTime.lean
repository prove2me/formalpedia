-- Prove2me | solution 1 for RecursionToBound.countIsPolynomialTime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T12:20:56.749229+00:00
-- url     : https://prove2.me/submissions/cea159a3-91ee-489f-88ab-b4e5a5f05168

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_e4.hex_6f.Def_RecursionToBound_Cert_Exponent
import Definitions.hex_60.hex_fc.Def_VariableBound_MainPrinted
import Definitions.hex_aa.hex_8e.Def_StepSparsify_CertWalk
import Definitions.hex_98.hex_9d.Def_CountKSatRate_Cert
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_b5.hex_df.Def_ToTuring_Poly_Sat
import Definitions.hex_99.hex_c7.Def_ToTuring_Poly_NetFun
import Definitions.hex_70.hex_c2.Def_RecursionToBound_Cert_Top
import Theorems.hex_a7.hex_94.Thm_RecursionToBound_count_polyT
import Theorems.hex_0a.hex_7e.Thm_RecursionToBound_expo_polyT
import Theorems.hex_9f.hex_6d.Thm_VariableBound_certCountDc


set_option autoImplicit false
section
section
open RecursionToBound
open Groundwork Groundwork.Prog Groundwork.Sparsify CountKSat CountKSat.Poly PaddedDescent PaddedDescent.F CountKSatRate CountKSatRate.Cert ClauseBound.Alg UniformInK VariableBound SparsificationLemma
variable {α : Type} [Enc α]
namespace RecursionToBound
theorem _root_.solution : CountIsPolynomialTime :=
  fun _ _ S hP n₁ _ _ hpick hnum => ⟨count_polyT S certCountDc hP n₁ hpick hnum, expo_polyT S hP n₁ hpick hnum⟩
end RecursionToBound
