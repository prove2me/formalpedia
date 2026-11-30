-- Prove2me | solution 1 for ClauseBound.ParityChecks.TopOL.stCorrectO
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:33:43.997379+00:00
-- url     : https://prove2.me/submissions/92b7d86e-d699-48ea-bda2-18c6edf13861

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_9b.hex_0a.Def_ClauseBound_ParityChecks_TopDefs
import Definitions.hex_26.hex_bf.Def_CountKSatRate_Leaf
import Definitions.hex_77.hex_25.Def_PaddedDescent_Choice
import Definitions.hex_32.hex_c1.Def_CountKSat_Top_Count
import Definitions.hex_32.hex_c1.Def_CountKSat_Top_Count
import Definitions.hex_ba.hex_00.Def_ClauseBound_ParityChecks_TopOL
import Theorems.hex_d9.hex_ec.Thm_ClauseBound_ParityChecks_TopOL_planAtO_some
import Theorems.hex_05.hex_f3.Thm_ClauseBound_ParityChecks_TopOL_sq_le_tauOf
import Theorems.hex_8c.hex_1b.Thm_ClauseBound_ParityChecks_TopOL_two_le_nbOf
import Theorems.hex_f4.hex_a4.Thm_ClauseBound_ParityChecks_TopOL_lt_two_mul_nbOf
import Theorems.hex_3a.hex_fd.Thm_ClauseBound_ParityChecks_TopOL_i0_le_capM
import Theorems.hex_ba.hex_f6.Thm_ClauseBound_ParityChecks_exists_n0
import Theorems.hex_0c.hex_08.Thm_CountKSatRate_Leaf_spec
import Theorems.hex_55.hex_43.Thm_CountKSat_CountTop_outW_eq
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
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
import Theorems.hex_f9.hex_88.Thm_PaddedDescent_le_of_s0K_le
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
open ClauseBound ClauseBound.ParityChecks ClauseBound.ParityChecks.TopOL
open Groundwork Groundwork.Prog CountKSat PaddedDescent PaddedDescent.F CountKSatRate ClauseBound.Alg ClauseBound.TopN ClauseBound.ParityChecks
open WidthK (theta bsum leafC)
open PaddedDescent.F.Mark (WfL occ nSat)
namespace ClauseBound.ParityChecks.TopOL
theorem _root_.solution (hC : StCountOL) (hB : StBudgetO) (hPar : StParN) (hWC : StWalkCount) (hBr : StBruteC) (hD : StDecU) : StCorrectO := by
  intro c
  obtain ⟨n₁, hn₁⟩ := exists_n0 c
  refine ⟨max (2 ^ 20) n₁, ?_⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ = max (2 ^ 20) n₁ := ⟨_, rfl⟩
  rw [← hn₀]
  intro Idx _ S e C₀ Q hS slU k n φ hk h3 pad hpad
  have hdec : decU k (SatK.enc k φ) = (List.replicate n (), Decode.toN φ) := hD k n φ hk h3.1
  have hn : nK k (SatK.enc k φ) = n := by rw [nK, hdec, List.length_replicate]
  obtain ⟨i, hi⟩ : ∃ i, i = idxN k Q.pick (SatK.enc k φ) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = precN k Q.pick slU (SatK.enc k φ) := ⟨_, rfl⟩
  have hplan : planO S c n₀ k Q.pick slU (SatK.enc k φ) = planAtO S c n₀ k n i s := by rw [planO, hn, hi, hs]
  have hnum : (bif (planO S c n₀ k Q.pick slU (SatK.enc k φ)).isNone then bruteN k (SatK.enc k φ, pad)
      else numOL S k (idxN k Q.pick (SatK.enc k φ)) (precN k Q.pick slU (SatK.enc k φ)) (SatK.enc k φ, pad)) = SatK.numSat φ := by
    rw [eO, hplan, hn] at hpad
    rw [hplan, ← hi, ← hs]
    cases hpl : planAtO S c n₀ k n i s with
    | none =>
      rw [hpl, Option.getD_none] at hpad
      simpa using hBr k n φ hk h3 pad hpad
    | some v =>
      rw [hpl, Option.getD_some] at hpad
      obtain ⟨⟨c1, c2, c3, c4, c5⟩, c6⟩ := planAtO_some hS hpl
      have hblock : blockN k n s = 2 ^ betaN k s := min_eq_left c2
      obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = blockN k n s := ⟨_, rfl⟩
      rw [← hblock, ← hΔ] at c4 c5
      rw [c6, needO, pow_add, ← hΔ] at hpad
      have hp1 : 2 ^ needNet S i (UbOL k (S.K i) n Δ) (PbOL (S.K i) n Δ) 0 ≤ pad.length :=
        le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) hpad
      have hp2 : 2 ^ restO k (S.K i) n s ≤ pad.length := le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) hpad
      obtain ⟨b1, b2, b3, b4⟩ := hB k (S.K i) n s pad.length hk c1 hp2
      rw [← hΔ] at b1 b2
      have q1 : leafC (tauOf s) k + 2 ≤ Δ := by rw [hΔ, hblock]; exact (hPar k n s).1
      have hks : k ≤ s := le_of_s0K_le c1
      have hΔ2 : 2 ≤ Δ := by omega
      have hn20 : 2 ^ 20 ≤ n := le_trans (by rw [hn₀]; exact le_max_left _ _) c3
      have hnn₁ : n₁ ≤ n := le_trans (by rw [hn₀]; exact le_max_right _ _) c3
      have hnb : 2 ≤ nbOf n Δ := two_le_nbOf (by omega) c5
      have hoki : ∃ l, i = Q.idx l := ⟨_, hi.trans (Q.pick_idx _)⟩
      have hK2 : 2 ≤ S.K i := by obtain ⟨l, rfl⟩ := hoki; exact Q.K_two l
      simp only [Option.isNone_some, cond_false, numOL, hn]
      refine hWC k (tauOf s) n φ pad _ hk h3 (sq_le_tauOf hks) b3 b4 fun x hxl hx1 ho hs' => ?_
      obtain ⟨m1, m2, m3, m4⟩ := Leaf.spec hk hx1 ho hs'
      have hlen : (leafM x).length ≤ Δ * n := (m1.trans hxl).trans (Nat.mul_le_mul_right _ q1)
      unfold valO
      rw [← hΔ, hC Idx S (fun i => ∃ l, i = Q.idx l) Q.correct k pad i n Δ (leafM x) (2 / 2 ^ (10 * n)) hoki hK2 m2 (fun v => (m3 v).trans q1) hlen hnb
        (lt_two_mul_nbOf (by omega) (by omega))
        (fun hlt => by
          obtain ⟨e1, e2, e3, -⟩ := hn₁ n hnn₁ Δ (leafM x).length hΔ2 c4 hlt hlen
          exact ⟨e1, e2, e3, i0_le_capM hn20 _ _⟩)
        ⟨hp1, b1, b2⟩, m4]
  unfold AO
  simp only [hnum, hdec]
  exact CountTop.outW_eq _ _ _
end ClauseBound.ParityChecks.TopOL
