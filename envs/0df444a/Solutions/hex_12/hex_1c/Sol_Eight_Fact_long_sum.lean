-- Prove2me | solution 1 for Eight.Fact.long_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:22:07.2509+00:00
-- url     : https://prove2.me/submissions/ebc6c76b-9cae-4845-9f0a-4e02ce2db2cc

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_29.hex_cb.Def_Eight_SecCrossing_FactDefs
import Definitions.hex_62.hex_e1.Def_Eight_SecCrossing_Blocks
import Definitions.hex_a7.hex_33.Def_Eight_SecCrossing_Chunk
import Definitions.hex_07.hex_d6.Def_Eight_SecCrossing_MulOut
import Mathlib.Tactic
import Definitions.hex_7b.hex_a8.Def_Eight_SecCrossing_Fact
import Theorems.hex_2d.hex_e7.Thm_Eight_Fact_sum_words_count
import Theorems.hex_ea.hex_9c.Thm_Eight_Fact_fTop_long
import Theorems.hex_b3.hex_2f.Thm_Eight_Fact_fBot_long
import Theorems.hex_ea.hex_83.Thm_Eight_Fact_lenW_eq
import Theorems.hex_0d.hex_de.Thm_Eight_sum_words_add
import Theorems.hex_6c.hex_05.Thm_Groundwork_PolyT_count
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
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
attribute [local fun_prop] Groundwork.PolyT.count
attribute [local fun_prop] Groundwork.PolyT.length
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
open Eight
open Groundwork Groundwork.Prog PaddedDescent.F Finset
open Eight.Fact
namespace Eight.Fact
theorem _root_.solution (hC : StChunk) {tr : Bool} {lam i : ℕ} (hi : i ≤ tOf lam) {a b a' b' : List Bool} (ha : a.length = lam) (ha' : a'.length = lam)
    (hL : useLong tr lam i = true) :
    ∑ θ ∈ words (longCap tr (tOf lam) i), fTop (tr, i, a, b, θ) * fBot (tr, i, a', b', θ) =
      ∑ S ∈ (range (tOf lam)).powersetCard i, ∏ s ∈ range (tOf lam),
        if (decide (s ∈ S) != tr) = true then Rb (blkL a s) (blkL a' s) (blkL b s) (blkL b' s) else Rb (blkL a s) (blkL b s) (blkL a' s) (blkL b' s) := by
  have hcap : longCap tr (tOf lam) i = tOf lam + (3 * tOf lam + 3 * (bif tr then tOf lam - i else i)) := by
    cases tr <;> simp [longCap] <;> omega
  rw [hcap, sum_words_add, ← sum_words_count (tOf lam) i fun s β =>
    if (β != tr) = true then Rb (blkL a s) (blkL a' s) (blkL b s) (blkL b' s) else Rb (blkL a s) (blkL b s) (blkL a' s) (blkL b' s)]
  refine sum_congr rfl fun Q hQ => ?_
  have hQ := mem_words.1 hQ
  have e1 : ∀ w, fTop (tr, i, a, b, Q ++ w) = if Q.count true = i then prodL (tOf lam) (topAt tr Q w a b) else 0 := fun w => by
    subst ha; exact fTop_long hL hQ
  have e2 : ∀ w, fBot (tr, i, a', b', Q ++ w) = if Q.count true = i then prodL (tOf lam) (botAt tr Q w a' b') else 0 := fun w => by
    subst ha'; exact fBot_long hL hQ
  by_cases hc : Q.count true = i
  · rw [if_pos hc, ← lenW_eq hQ hc]
    refine Eq.trans (sum_congr rfl fun w _ => ?_) (hC tr (tOf lam) Q a b a' b')
    rw [e1, e2, if_pos hc, if_pos hc]
  · rw [if_neg hc]
    refine sum_eq_zero fun w _ => ?_
    rw [e1, if_neg hc, zero_mul]
end Eight.Fact
