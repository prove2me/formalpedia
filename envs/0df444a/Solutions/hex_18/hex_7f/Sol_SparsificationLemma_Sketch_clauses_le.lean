-- Prove2me | solution 1 for SparsificationLemma.Sketch.clauses_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:37:40.538005+00:00
-- url     : https://prove2.me/submissions/5fbb63bf-6164-44cb-820d-04a4419944e0

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_7a.hex_6a.Def_SparsificationLemma_StepSparsifyDefs
import Definitions.hex_52.hex_7a.Def_PaperSentencesStatement
import Definitions.hex_95.hex_51.Def_SparsificationLemma_Nodes
import Definitions.hex_3b.hex_ad.Def_SparsificationLemma_One
import Definitions.hex_54.hex_69.Def_SparsificationLemma_Side
import Definitions.hex_64.hex_d6.Def_SparsificationLemma_Len
import Definitions.hex_90.hex_12.Def_SparsificationLemma_Gen
import Definitions.hex_29.hex_49.Def_ThreeSatRateStatement
import Definitions.hex_06.hex_bd.Def_ClauseBoundStatement
import Definitions.hex_f6.hex_78.Def_CountKSatStatement
import Definitions.hex_70.hex_50.Def_PaddedDescent_F_MarkDeg
import Definitions.hex_70.hex_50.Def_PaddedDescent_F_MarkDeg
import Definitions.hex_8a.hex_cf.Def_SparsificationLemma_Sketch
import Theorems.hex_bc.hex_b4.Thm_CountKSatRate_Leaf_length_sideU_le
import Theorems.hex_cb.hex_b5.Thm_Groundwork_DecodeK_IsKCNF_length_le
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_63.hex_93.Thm_Groundwork_TM_beq_LR
import Theorems.hex_70.hex_73.Thm_Groundwork_TM_beq_RL
import Theorems.hex_19.hex_94.Thm_Groundwork_TM_beq_bL
import Theorems.hex_df.hex_01.Thm_Groundwork_TM_beq_bR
import Theorems.hex_e0.hex_f7.Thm_Groundwork_TM_length_mirror
import Theorems.hex_36.hex_f5.Thm_Groundwork_TM_st4_cnt
import Theorems.hex_f8.hex_6c.Thm_Groundwork_TM_st4_src
import Theorems.hex_f3.hex_a3.Thm_Groundwork_TM_st4_t1
import Theorems.hex_74.hex_94.Thm_Groundwork_TM_st4_t2
import Theorems.hex_4b.hex_17.Thm_Groundwork_TM_st_a
import Theorems.hex_68.hex_c2.Thm_Groundwork_TM_st_b
import Theorems.hex_90.hex_2a.Thm_Groundwork_TM_st_cnt
import Theorems.hex_d9.hex_56.Thm_Groundwork_TM_st_main
import Theorems.hex_7c.hex_f2.Thm_Groundwork_TM_upd4_cnt
import Theorems.hex_53.hex_c1.Thm_Groundwork_TM_upd4_src
import Theorems.hex_82.hex_28.Thm_Groundwork_TM_upd4_t1
import Theorems.hex_d2.hex_7d.Thm_Groundwork_TM_upd4_t2
import Theorems.hex_07.hex_ae.Thm_Groundwork_TM_upd_a
import Theorems.hex_88.hex_98.Thm_Groundwork_TM_upd_b
import Theorems.hex_d5.hex_c4.Thm_Groundwork_TM_upd_main
import Theorems.hex_a6.hex_56.Thm_Groundwork_TM_update_withIO
import Theorems.hex_cf.hex_4e.Thm_Groundwork_length_toWord
import Theorems.hex_37.hex_fd.Thm_Groundwork_mem_words
import Theorems.hex_ad.hex_2f.Thm_Groundwork_size_bool
import Theorems.hex_55.hex_28.Thm_Groundwork_size_inl
import Theorems.hex_f0.hex_c4.Thm_Groundwork_size_inr
import Theorems.hex_30.hex_8d.Thm_Groundwork_size_int
import Theorems.hex_53.hex_6b.Thm_Groundwork_size_list
import Theorems.hex_6a.hex_ca.Thm_Groundwork_size_nat
import Theorems.hex_c3.hex_ba.Thm_Groundwork_size_none
import Theorems.hex_4a.hex_26.Thm_Groundwork_size_prod
import Theorems.hex_96.hex_2b.Thm_Groundwork_size_some
import Theorems.hex_88.hex_ee.Thm_Groundwork_size_unit
import Theorems.hex_bf.hex_62.Thm_PaddedDescent_F_Mark_Deg_length_occ_le_of_none
import Theorems.hex_85.hex_8d.Thm_Sat3_Is3CNF_length_le
import Theorems.hex_84.hex_dc.Thm_SparsificationLemma_length_sideU_le
import Theorems.hex_5f.hex_73.Thm_SparsificationLemma_mem_nodesOf_of_mem_leaves
import Theorems.hex_f2.hex_9e.Thm_SparsificationLemma_node_facts
import Theorems.hex_56.hex_ca.Thm_SparsificationLemma_stGen
import Theorems.hex_54.hex_c9.Thm_SparsificationLemma_stLenOfOcc
import Theorems.hex_59.hex_b4.Thm_SparsificationLemma_stSide
attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local simp] Groundwork.Host.upd_none
attribute [local simp] Groundwork.Host.withIO_none
attribute [local simp] Groundwork.Host.withIO_some
attribute [local simp] Groundwork.TM.beq_LR
attribute [local simp] Groundwork.TM.beq_RL
attribute [local simp] Groundwork.TM.beq_bL
attribute [local simp] Groundwork.TM.beq_bR
attribute [local simp] Groundwork.TM.length_mirror
attribute [local simp] Groundwork.TM.st4_cnt
attribute [local simp] Groundwork.TM.st4_src
attribute [local simp] Groundwork.TM.st4_t1
attribute [local simp] Groundwork.TM.st4_t2
attribute [local simp] Groundwork.TM.st_a
attribute [local simp] Groundwork.TM.st_b
attribute [local simp] Groundwork.TM.st_cnt
attribute [local simp] Groundwork.TM.st_main
attribute [local simp] Groundwork.TM.upd4_cnt
attribute [local simp] Groundwork.TM.upd4_src
attribute [local simp] Groundwork.TM.upd4_t1
attribute [local simp] Groundwork.TM.upd4_t2
attribute [local simp] Groundwork.TM.upd_a
attribute [local simp] Groundwork.TM.upd_b
attribute [local simp] Groundwork.TM.upd_main
attribute [local simp] Groundwork.TM.update_withIO
attribute [local simp] Groundwork.length_toWord
attribute [local simp] Groundwork.mem_words
attribute [local simp] Groundwork.size_bool
attribute [local simp] Groundwork.size_inl
attribute [local simp] Groundwork.size_inr
attribute [local simp] Groundwork.size_int
attribute [local simp] Groundwork.size_list
attribute [local simp] Groundwork.size_nat
attribute [local simp] Groundwork.size_none
attribute [local simp] Groundwork.size_prod
attribute [local simp] Groundwork.size_some
attribute [local simp] Groundwork.size_unit



set_option autoImplicit false
section
section
open SparsificationLemma SparsificationLemma.Sketch
open Finset Groundwork Groundwork.Prog Groundwork.Sparsify WidthK WidthK.Prog CountKSat CountKSatRate UniformInK
namespace SparsificationLemma.Sketch
theorem _root_.solution {k τ n D : ℕ} {θ β : ℕ → ℕ} {ψ : PFml} (hk : 1 ≤ k) (hτ : 1 ≤ τ) (hT : ThrC k τ θ β) (hD : (∑ i ∈ range k, β i) * n ≤ D) (hψ : IsKCNF k n ψ) :
    ∀ x ∈ tree θ k D ψ, x.1.length ≤ (2 * ∑ j ∈ range k, θ j) * n ∧ (sideU x.2).length ≤ 2 * n ∧ (out x).length ≤ (2 * (∑ j ∈ range k, θ j) + 2) * n := by
  intro x hx
  obtain ⟨f1, -, f3, -, f5, -⟩ := node_facts hT hψ D x (mem_nodesOf_of_mem_leaves _ _ _ x hx)
  have hst : stepK θ k x.1 = none := by simpa [stepC, stepK] using (stGen stSide k τ n D θ β hk hτ hT hD ψ hψ).1 x hx
  have h1 : x.1.length ≤ (2 * ∑ j ∈ range k, θ j) * n :=
    stLenOfOcc k n _ x.1 f3 fun v => PaddedDescent.F.Mark.Deg.length_occ_le_of_none hT.pos f1 (fun C hC => ⟨(f3 C hC).1, (f3 C hC).2.1⟩) hst v
  have h2 : (sideU x.2).length ≤ 2 * n := length_sideU_le fun C hC l hl => by
    obtain ⟨l', rfl, hl'⟩ := f5 C hC
    rwa [List.mem_singleton.1 hl]
  refine ⟨h1, h2, ?_⟩
  have h3 : (out x).length ≤ (sideU x.2).length + x.1.length := by
    rw [← List.length_append]
    exact (List.dedup_sublist _).length_le
  rw [Nat.add_mul]
  omega
end SparsificationLemma.Sketch
