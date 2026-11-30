-- Prove2me | Definitions.hex_84.hex_12.Def_CircuitLowerBound_Alg_Machine
-- name    : CircuitLowerBound_Alg_Machine
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T22:46:04.547672+00:00
-- url     : https://prove2.me/theorems/8412edcf-95d5-47e6-8dc9-ae16eb243a60
-- title:
--   Machine
-- statement:
--   Definitions and structural lemmas for Machine, from Anthropic’s pinned ETH development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Alg/Machine.lean

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_17.hex_a7.Def_CircuitLowerBound_Alg_Parse
import Definitions.hex_2f.hex_44.Def_GraphProblems_Engine
import Definitions.hex_89.hex_e0.Def_PaddedDescent_Host
import Mathlib.Tactic
import Theorems.hex_7f.hex_6d.Thm_CircuitLowerBound_Parse_decC_polyT
import Theorems.hex_4b.hex_cc.Thm_CircuitLowerBound_Parse_gateOfW_polyT
import Theorems.hex_48.hex_ff.Thm_CircuitLowerBound_Parse_ones_polyT
import Theorems.hex_fa.hex_0a.Thm_CircuitLowerBound_Parse_ones_unary
import Theorems.hex_50.hex_f4.Thm_CircuitLowerBound_Parse_rest_polyT
import Theorems.hex_da.hex_a6.Thm_CircuitLowerBound_Parse_wfB_polyT
import Theorems.hex_01.hex_c7.Thm_Groundwork_DecodeK_clauseDec_polyT
import Theorems.hex_23.hex_71.Thm_Groundwork_Decode_clauseDec_polyT
import Theorems.hex_47.hex_d6.Thm_Groundwork_Decode_slotDec_polyT
import Theorems.hex_41.hex_05.Thm_Groundwork_Decode_width_polyT
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_59.hex_74.Thm_Groundwork_PolyT_any
import Theorems.hex_e1.hex_e4.Thm_Groundwork_PolyT_comp
import Theorems.hex_2e.hex_bb.Thm_Groundwork_PolyT_const
import Theorems.hex_87.hex_51.Thm_Groundwork_PolyT_contains
import Theorems.hex_6c.hex_05.Thm_Groundwork_PolyT_count
import Theorems.hex_89.hex_c0.Thm_Groundwork_PolyT_countP
import Theorems.hex_b7.hex_1b.Thm_Groundwork_PolyT_decide_mem
import Theorems.hex_ea.hex_34.Thm_Groundwork_PolyT_dedup
import Theorems.hex_be.hex_1b.Thm_Groundwork_PolyT_div
import Theorems.hex_19.hex_d9.Thm_Groundwork_PolyT_div_pow
import Theorems.hex_fd.hex_6b.Thm_Groundwork_PolyT_dropWhile
import Theorems.hex_c6.hex_24.Thm_Groundwork_PolyT_elem
import Theorems.hex_f6.hex_ab.Thm_Groundwork_PolyT_filter
import Theorems.hex_c4.hex_a6.Thm_Groundwork_PolyT_filterMap
import Theorems.hex_62.hex_e5.Thm_Groundwork_PolyT_flatMap
import Theorems.hex_09.hex_31.Thm_Groundwork_PolyT_fst
import Theorems.hex_df.hex_ff.Thm_Groundwork_PolyT_idxOf
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_36.hex_ba.Thm_Groundwork_PolyT_mod
import Theorems.hex_aa.hex_43.Thm_Groundwork_PolyT_mul
import Theorems.hex_81.hex_72.Thm_Groundwork_PolyT_optionElim
import Theorems.hex_4d.hex_f9.Thm_Groundwork_PolyT_pow_const
import Theorems.hex_85.hex_f5.Thm_Groundwork_PolyT_prodMk
import Theorems.hex_60.hex_b3.Thm_Groundwork_PolyT_product
import Theorems.hex_f6.hex_28.Thm_Groundwork_PolyT_snd
import Theorems.hex_0a.hex_8c.Thm_Groundwork_PolyT_sprod
import Theorems.hex_fa.hex_16.Thm_Groundwork_PolyT_sum
import Theorems.hex_36.hex_72.Thm_Groundwork_PolyT_sumElim
import Theorems.hex_19.hex_1d.Thm_Groundwork_PolyT_takeWhile
import Theorems.hex_21.hex_44.Thm_Groundwork_PolyT_testBit
import Theorems.hex_10.hex_38.Thm_Groundwork_Prog_Count_linkB_polyT
import Theorems.hex_6a.hex_72.Thm_Groundwork_Prog_Count_links_polyT
import Theorems.hex_47.hex_80.Thm_Groundwork_Prog_Count_litAt_polyT
import Theorems.hex_4b.hex_20.Thm_Groundwork_Prog_Count_locals_polyT
import Theorems.hex_b4.hex_ca.Thm_Groundwork_Prog_Count_mu_polyT
import Theorems.hex_f7.hex_0e.Thm_Groundwork_Prog_Count_rows_polyT
import Theorems.hex_dd.hex_8b.Thm_Groundwork_Prog_Count_slotsOf_polyT
import Theorems.hex_75.hex_d5.Thm_Groundwork_Prog_Count_varAt_polyT
import Theorems.hex_b6.hex_87.Thm_Groundwork_Prog_NetE_Pc_polyT
import Theorems.hex_b3.hex_93.Thm_Groundwork_Prog_NetE_betaC_polyT
import Theorems.hex_da.hex_cd.Thm_Groundwork_Prog_NetE_capWord_polyT
import Theorems.hex_1e.hex_93.Thm_Groundwork_Prog_NetE_cap_polyT
import Theorems.hex_1f.hex_c2.Thm_Groundwork_Prog_NetE_col_polyT
import Theorems.hex_79.hex_49.Thm_Groundwork_Prog_NetE_lAt_polyT
import Theorems.hex_10.hex_d3.Thm_Groundwork_Prog_NetE_labOf_polyT
import Theorems.hex_3b.hex_7c.Thm_Groundwork_Prog_NetE_lbLen_polyT
import Theorems.hex_dc.hex_3c.Thm_Groundwork_Prog_NetE_lbLens_polyT
import Theorems.hex_77.hex_13.Thm_Groundwork_Prog_NetE_members_polyT
import Theorems.hex_33.hex_8d.Thm_Groundwork_Prog_NetE_n_polyT
import Theorems.hex_56.hex_ce.Thm_Groundwork_Prog_NetE_prs_polyT
import Theorems.hex_fd.hex_14.Thm_Groundwork_Prog_NetE_stLens_polyT
import Theorems.hex_80.hex_ea.Thm_Groundwork_Prog_NetE_zA_polyT
import Theorems.hex_2a.hex_40.Thm_Groundwork_Prog_NetE_zAt_polyT
import Theorems.hex_76.hex_45.Thm_Groundwork_Prog_NetE_zOf_polyT
import Theorems.hex_b0.hex_2c.Thm_Groundwork_Sparsify_polyT_addP
import Theorems.hex_7b.hex_03.Thm_Groundwork_Sparsify_polyT_canonP
import Theorems.hex_a4.hex_b1.Thm_Groundwork_Sparsify_polyT_greedyP
import Theorems.hex_3e.hex_2d.Thm_Groundwork_Sparsify_polyT_litsOf
import Theorems.hex_58.hex_56.Thm_Groundwork_Sparsify_polyT_minusP
import Theorems.hex_05.hex_42.Thm_Groundwork_Sparsify_polyT_overP
import Theorems.hex_3c.hex_94.Thm_Groundwork_Sparsify_polyT_pickP
import Theorems.hex_96.hex_37.Thm_Groundwork_Sparsify_polyT_redP
import Theorems.hex_b7.hex_fd.Thm_Groundwork_Sparsify_polyT_rootP
import Theorems.hex_ab.hex_e9.Thm_Groundwork_Sparsify_polyT_stepP
import Theorems.hex_6d.hex_ae.Thm_Groundwork_Sparsify_polyT_subP
import Theorems.hex_aa.hex_0a.Thm_Groundwork_block_polyT
import Theorems.hex_33.hex_d3.Thm_Groundwork_digit_polyT
import Theorems.hex_6d.hex_3a.Thm_Groundwork_query0_polyT
import Theorems.hex_c7.hex_60.Thm_Groundwork_tri_polyT
import Theorems.hex_a4.hex_74.Thm_P2M_Groundwork_PolyT_chunks__bc5b8682856d
import Theorems.hex_c4.hex_6c.Thm_P2M_Groundwork_PolyT_cond__4c673073da15
import Theorems.hex_f7.hex_fc.Thm_P2M_Groundwork_PolyT_cons__3a60f43a3b86
import Theorems.hex_a0.hex_24.Thm_P2M_Groundwork_PolyT_find__e812ffd764ea
import Theorems.hex_fa.hex_04.Thm_P2M_Groundwork_PolyT_id__1c5d0f44cc8f
import Theorems.hex_88.hex_8b.Thm_P2M_Groundwork_PolyT_inl__78f4b62d65a1
import Theorems.hex_79.hex_df.Thm_P2M_Groundwork_PolyT_inr__53ca1f30b2d3
import Theorems.hex_d2.hex_e5.Thm_P2M_Groundwork_PolyT_ite__226169acf219
import Theorems.hex_3f.hex_d1.Thm_P2M_Groundwork_PolyT_log2__935ea318e2e8
import Theorems.hex_7a.hex_a9.Thm_P2M_Groundwork_PolyT_ofWord__0eb069943014
import Theorems.hex_6f.hex_03.Thm_P2M_Groundwork_PolyT_size__c8c8eb1b342f
import Theorems.hex_cc.hex_6e.Thm_P2M_Groundwork_PolyT_some__e6a32bd6af45
import Theorems.hex_19.hex_98.Thm_PaddedDescent_F_cap_polyT
import Theorems.hex_7c.hex_f9.Thm_WidthK_Prog_polyT_heartsP
import Theorems.hex_bc.hex_a4.Thm_WidthK_Prog_polyT_maskP
import Theorems.hex_90.hex_57.Thm_WidthK_Prog_polyT_pickK
import Theorems.hex_00.hex_1a.Thm_WidthK_Prog_polyT_stepK
import Theorems.hex_51.hex_6a.Thm_WidthK_Prog_polyT_tryT
attribute [local fun_prop] CircuitLowerBound.Parse.decC_polyT
attribute [local fun_prop] CircuitLowerBound.Parse.gateOfW_polyT
attribute [local fun_prop] CircuitLowerBound.Parse.ones_polyT
attribute [local fun_prop] CircuitLowerBound.Parse.ones_unary
attribute [local fun_prop] CircuitLowerBound.Parse.rest_polyT
attribute [local fun_prop] CircuitLowerBound.Parse.wfB_polyT
attribute [local fun_prop] Groundwork.Decode.clauseDec_polyT
attribute [local fun_prop] Groundwork.Decode.slotDec_polyT
attribute [local fun_prop] Groundwork.Decode.width_polyT
attribute [local fun_prop] Groundwork.DecodeK.clauseDec_polyT
attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.any
attribute [local fun_prop] Groundwork.PolyT.comp
attribute [local fun_prop] Groundwork.PolyT.const
attribute [local fun_prop] Groundwork.PolyT.contains
attribute [local fun_prop] Groundwork.PolyT.count
attribute [local fun_prop] Groundwork.PolyT.countP
attribute [local fun_prop] Groundwork.PolyT.decide_mem
attribute [local fun_prop] Groundwork.PolyT.dedup
attribute [local fun_prop] Groundwork.PolyT.div
attribute [local fun_prop] Groundwork.PolyT.div_pow
attribute [local fun_prop] Groundwork.PolyT.dropWhile
attribute [local fun_prop] Groundwork.PolyT.elem
attribute [local fun_prop] Groundwork.PolyT.filter
attribute [local fun_prop] Groundwork.PolyT.filterMap
attribute [local fun_prop] Groundwork.PolyT.flatMap
attribute [local fun_prop] Groundwork.PolyT.fst
attribute [local fun_prop] Groundwork.PolyT.idxOf
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local fun_prop] Groundwork.PolyT.map
attribute [local fun_prop] Groundwork.PolyT.mod
attribute [local fun_prop] Groundwork.PolyT.mul
attribute [local fun_prop] Groundwork.PolyT.optionElim
attribute [local fun_prop] Groundwork.PolyT.pow_const
attribute [local fun_prop] Groundwork.PolyT.prodMk
attribute [local fun_prop] Groundwork.PolyT.product
attribute [local fun_prop] Groundwork.PolyT.snd
attribute [local fun_prop] Groundwork.PolyT.sprod
attribute [local fun_prop] Groundwork.PolyT.sum
attribute [local fun_prop] Groundwork.PolyT.sumElim
attribute [local fun_prop] Groundwork.PolyT.takeWhile
attribute [local fun_prop] Groundwork.PolyT.testBit
attribute [local fun_prop] Groundwork.Prog.Count.linkB_polyT
attribute [local fun_prop] Groundwork.Prog.Count.links_polyT
attribute [local fun_prop] Groundwork.Prog.Count.litAt_polyT
attribute [local fun_prop] Groundwork.Prog.Count.locals_polyT
attribute [local fun_prop] Groundwork.Prog.Count.mu_polyT
attribute [local fun_prop] Groundwork.Prog.Count.rows_polyT
attribute [local fun_prop] Groundwork.Prog.Count.slotsOf_polyT
attribute [local fun_prop] Groundwork.Prog.Count.varAt_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.Pc_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.betaC_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.capWord_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.cap_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.col_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.lAt_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.labOf_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.lbLen_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.lbLens_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.members_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.n_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.prs_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.stLens_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.zA_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.zAt_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.zOf_polyT
attribute [local fun_prop] Groundwork.Sparsify.polyT_addP
attribute [local fun_prop] Groundwork.Sparsify.polyT_canonP
attribute [local fun_prop] Groundwork.Sparsify.polyT_greedyP
attribute [local fun_prop] Groundwork.Sparsify.polyT_litsOf
attribute [local fun_prop] Groundwork.Sparsify.polyT_minusP
attribute [local fun_prop] Groundwork.Sparsify.polyT_overP
attribute [local fun_prop] Groundwork.Sparsify.polyT_pickP
attribute [local fun_prop] Groundwork.Sparsify.polyT_redP
attribute [local fun_prop] Groundwork.Sparsify.polyT_rootP
attribute [local fun_prop] Groundwork.Sparsify.polyT_stepP
attribute [local fun_prop] Groundwork.Sparsify.polyT_subP
attribute [local fun_prop] Groundwork.block_polyT
attribute [local fun_prop] Groundwork.digit_polyT
attribute [local fun_prop] Groundwork.query0_polyT
attribute [local fun_prop] Groundwork.tri_polyT
attribute [local fun_prop] P2M_Groundwork_PolyT_chunks__bc5b8682856d
attribute [local fun_prop] P2M_Groundwork_PolyT_cond__4c673073da15
attribute [local fun_prop] P2M_Groundwork_PolyT_cons__3a60f43a3b86
attribute [local fun_prop] P2M_Groundwork_PolyT_find__e812ffd764ea
attribute [local fun_prop] P2M_Groundwork_PolyT_id__1c5d0f44cc8f
attribute [local fun_prop] P2M_Groundwork_PolyT_inl__78f4b62d65a1
attribute [local fun_prop] P2M_Groundwork_PolyT_inr__53ca1f30b2d3
attribute [local fun_prop] P2M_Groundwork_PolyT_ite__226169acf219
attribute [local fun_prop] P2M_Groundwork_PolyT_log2__935ea318e2e8
attribute [local fun_prop] P2M_Groundwork_PolyT_ofWord__0eb069943014
attribute [local fun_prop] P2M_Groundwork_PolyT_size__c8c8eb1b342f
attribute [local fun_prop] P2M_Groundwork_PolyT_some__e6a32bd6af45
attribute [local fun_prop] PaddedDescent.F.cap_polyT
attribute [local fun_prop] WidthK.Prog.polyT_heartsP
attribute [local fun_prop] WidthK.Prog.polyT_maskP
attribute [local fun_prop] WidthK.Prog.polyT_pickK
attribute [local fun_prop] WidthK.Prog.polyT_stepK
attribute [local fun_prop] WidthK.Prog.polyT_tryT


set_option autoImplicit false
section
section
namespace CircuitLowerBound
open ENP Groundwork Turing Parse
namespace Alg
def uOf (x : List Bool) : List Unit := (x.takeWhile id).map fun _ => ()
def preG (cd : List Unit → MCode) (nx : List Unit → ℕ) (lt eq : List Unit → Bool) (ft : MCode × List Unit × ℕ → Bool)
    (F : (MCode × List Unit × ℕ) × List GateD → List Unit × Cnf) (fb : List Unit → Bool) (x : List Bool) : List Unit × Cnf :=
  bif lt (uOf x) then
    (bif ft (cd (uOf x), uOf x, nx (uOf x)) then
      (bif wfB (uOf x).length (decC (rest x)) then F ((cd (uOf x), uOf x, nx (uOf x)), decC (rest x)) else ([], []))
    else ([], [[]]))
  else (bif eq (uOf x) then (bif fb (uOf x) then ([], []) else ([], [[]])) else ([], [[]]))
def pre (F : (MCode × List Unit × ℕ) × List GateD → List Unit × Cnf) (fb : List Unit → Bool) : List Bool → List Unit × Cnf :=
  preG (fun u => codeOf (nu u.length)) (fun u => next u.length) (fun u => decide (pos u.length < top (nu u.length)))
    (fun u => decide (pos u.length = top (nu u.length))) (fun p => decide (Fits p.1 p.2.1.length p.2.2)) F fb
def isZ (w : List Bool) : Bool := w.all (!·)
def algo (E : Stepped (List Unit × Prog.Fml) (List Bool)) (F : (MCode × List Unit × ℕ) × List GateD → List Unit × Cnf) (fb : List Unit → Bool) :
    Stepped (List Bool) Bool := Stepped.mapOut (Stepped.mapIn (pre F fb) E) isZ
variable {F : (MCode × List Unit × ℕ) × List GateD → List Unit × Cnf} {fb : List Unit → Bool}
def FormOK (a₀ : ℕ) (g : MCode → ℕ) (F : (MCode × List Unit × ℕ) × List GateD → List Unit × Cnf) : Prop :=
  ∀ (e : MCode) (L P : ℕ) (C : List GateD), Fits e L P → WF L C →
    Shaped3 (F ((e, List.replicate L (), P), C)).1.length (F ((e, List.replicate L (), P), C)).2 ∧
    (F ((e, List.replicate L (), P), C)).1.length ≤ 3 * C.length + a₀ * (L + 1) + g e ∧
    (Sat (F ((e, List.replicate L (), P), C)).2 ↔ ¬∀ D ∈ tabF e L P, ∃ l ∈ D, eval (toC C) (toWord L l.1) = l.2)
def FlipOK (fb : List Unit → Bool) : Prop := ∀ m : ℕ, pos m = top (nu m) →
  (fb (List.replicate m ()) = true ↔ Fits (codeOf (nu m)) (2 ^ nu m) (2 ^ nu m) ∧ Sat (tabF (codeOf (nu m)) (2 ^ nu m) (2 ^ nu m)))
variable {a₀ : ℕ} {g : MCode → ℕ}
def EngineOK (E : Stepped (List Unit × Prog.Fml) (List Bool)) (c : ℕ) (δ : ℝ) : Prop := ∀ (N : ℕ) (ψ : Prog.Fml),
  (∀ C ∈ ψ, C.length ≤ 3 ∧ ∀ l ∈ C, l.1 < N) → ψ.Nodup →
    ∃ T : ℕ, E.Runs (List.replicate N (), ψ) T (c * (N + 2) ^ c) (SatK.binary N (CountKSat.cntN N ψ)) ∧ (T : ℝ) ≤ c * (2 : ℝ) ^ (δ * N)
theorem preG_polyT {cd : List Unit → MCode} {nx : List Unit → ℕ} {lt eq : List Unit → Bool} {ft : MCode × List Unit × ℕ → Bool}
    (h1 : PolyT cd) (h2 : PolyT nx) (h3 : PolyT lt) (h4 : PolyT eq) (h5 : PolyT ft) (h6 : PolyT F) (h7 : PolyT fb) :
    PolyT (preG cd nx lt eq ft F fb) := by
  unfold preG uOf
  fun_prop
theorem pre_polyT (hS : StCertSched) (h6 : PolyT F) (h7 : PolyT fb) : PolyT (pre F fb) :=
  preG_polyT hS.1 hS.2.1 hS.2.2.2.1 hS.2.2.2.2.1 hS.2.2.2.2.2 h6 h7
theorem isZ_polyT : PolyT isZ := by
  unfold isZ
  fun_prop
@[instance_reducible] def isPolyT_algo {E : Stepped (List Unit × Prog.Fml) (List Bool)} [IsPolyT E] (hS : StCertSched) (h6 : PolyT F) (h7 : PolyT fb) :
    IsPolyT (algo E F fb) :=
  haveI := IsPolyT.mapIn (M := E) (pre_polyT hS h6 h7)
  IsPolyT.mapOut (M := Stepped.mapIn (pre F fb) E) isZ_polyT
end Alg
end CircuitLowerBound


