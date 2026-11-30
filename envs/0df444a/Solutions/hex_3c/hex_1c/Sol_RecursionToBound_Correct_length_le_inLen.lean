-- Prove2me | solution 1 for RecursionToBound.Correct.length_le_inLen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T09:56:34.285092+00:00
-- url     : https://prove2.me/submissions/87c2b657-a95b-4d6b-8df4-4004c17b14c4

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_12.hex_be.Def_RecursionToBound_Defs
import Definitions.hex_8e.hex_7c.Def_RecursionToBound_Tree
import Definitions.hex_8a.hex_06.Def_PairsToBound_Width
import Definitions.hex_40.hex_b4.Def_PairsToBound_Exhaust
import Definitions.hex_61.hex_fa.Def_SparsificationLemma_StepSparsify
import Definitions.hex_54.hex_69.Def_SparsificationLemma_Side
import Definitions.hex_3b.hex_ad.Def_SparsificationLemma_One
import Definitions.hex_90.hex_12.Def_SparsificationLemma_Gen
import Definitions.hex_64.hex_d6.Def_SparsificationLemma_Len
import Definitions.hex_37.hex_82.Def_SparsificationLemma_Cal_Facts
import Definitions.hex_a0.hex_d7.Def_SparsificationLemma_Cal_Beta
import Definitions.hex_31.hex_e1.Def_SparsificationLemma_Cal_Thr
import Definitions.hex_ed.hex_81.Def_SparsificationLemma_Cal_Alpha
import Definitions.hex_26.hex_32.Def_StepSparsify_Walk
import Definitions.hex_61.hex_1f.Def_UniformInK_Tree_Stack
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_b3.hex_e3.Def_CountKSatRate_Walk
import Definitions.hex_7e.hex_c0.Def_CountKSatRate_Brute
import Definitions.hex_44.hex_f6.Def_RecursionWithPieces_Main
import Definitions.hex_d2.hex_dc.Def_VariableBound_Printed_VariablesA_Level
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_12.hex_fd.Def_WidthK_Decode
import Definitions.hex_99.hex_c7.Def_ToTuring_Poly_NetFun
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Definitions.hex_5a.hex_72.Def_RecursionToBound_Correct
import Theorems.hex_b1.hex_bb.Thm_ClauseBound_Alg_End_length_enc
import Theorems.hex_89.hex_08.Thm_ClauseBound_Alg_End_length_enc_succ_le
import Theorems.hex_0a.hex_98.Thm_Groundwork_DecodeK_length_enc
import Theorems.hex_51.hex_bf.Thm_Groundwork_DecodeK_length_enc_succ_le
import Theorems.hex_03.hex_0e.Thm_Groundwork_Decode_length_enc
import Theorems.hex_aa.hex_e9.Thm_Groundwork_Decode_length_enc_succ_le
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_f4.hex_ec.Thm_Groundwork_Prog_SatTopK_length_enc
import Theorems.hex_b5.hex_bf.Thm_PaddedDescent_F_Mark_Code_length_enc
import Theorems.hex_37.hex_af.Thm_PairsToBound_length_enc_succ_le
import Theorems.hex_57.hex_fa.Thm_UniformInK_Time_length_enc_succ_le
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open RecursionToBound
open Finset Turing Groundwork Groundwork.Prog PaddedDescent PaddedDescent.F CountKSat CountKSatRate ClauseBound.Alg ClauseBound.TopN ClauseBound.ParityChecks UniformInK VariableBound VariableBound.Net SparsificationLemma MainTheoremForms PairsToBound
open PaddedDescent.F.Mark (occ)
open Sat3 (CNF)
open PaddedDescent.F.Mark (WfL nSat)
open Groundwork.Sparsify (PFml leaves round)
open RecursionToBound.Correct
namespace RecursionToBound.Correct
theorem _root_.solution {k n : ℕ} {φ : CNF n} (hk : 1 ≤ k) (hφ : SatK.IsKCNF k φ) : φ.length ≤ inLen k n := by
  have h := DecodeK.length_enc k φ
  have h' := DecodeK.length_enc_succ_le (φ := φ) hφ
  have hB : 0 < k * (Nat.log2 (2 * n) + 1) := Nat.mul_pos hk (Nat.succ_pos _)
  have := Nat.le_mul_of_pos_right φ.length hB
  unfold inLen
  omega
end RecursionToBound.Correct
