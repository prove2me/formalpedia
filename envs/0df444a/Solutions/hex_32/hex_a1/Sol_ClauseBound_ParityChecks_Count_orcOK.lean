-- Prove2me | solution 1 for ClauseBound.ParityChecks.Count.orcOK
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:21:20.190992+00:00
-- url     : https://prove2.me/submissions/64f9b531-bf21-4792-adc4-6afa6ce351ad

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_5f.hex_a9.Def_ClauseBound_ParityChecks_ProgDefs
import Definitions.hex_b0.hex_4a.Def_ClauseBound_ParityChecks_Run
import Definitions.hex_f4.hex_be.Def_ClauseBound_ParityChecks_RunF
import Definitions.hex_ee.hex_92.Def_PaddedDescent_F_Eval
import Definitions.hex_ee.hex_92.Def_PaddedDescent_F_Eval
import Definitions.hex_34.hex_0f.Def_ClauseBound_ParityChecks_Count
import Theorems.hex_a5.hex_06.Thm_ClauseBound_ParityChecks_Count_Lof_pad
import Theorems.hex_ce.hex_1a.Thm_ClauseBound_ParityChecks_Count_incL_pad
import Theorems.hex_86.hex_ad.Thm_ClauseBound_ParityChecks_Count_wfC_pad
import Theorems.hex_8d.hex_3c.Thm_ClauseBound_ParityChecks_Count_lam_subset
import Theorems.hex_69.hex_cf.Thm_ClauseBound_ParityChecks_Count_tent_mono
import Theorems.hex_29.hex_d9.Thm_ClauseBound_ParityChecks_Count_getD2
import Theorems.hex_7e.hex_db.Thm_ClauseBound_ParityChecks_Count_getD3
import Theorems.hex_cd.hex_19.Thm_ClauseBound_ParityChecks_Count_ev3
import Theorems.hex_20.hex_70.Thm_ClauseBound_ParityChecks_Count_ev2
import Theorems.hex_dd.hex_fa.Thm_ClauseBound_ParityChecks_Num_all_ok
import Theorems.hex_2a.hex_fa.Thm_ClauseBound_ParityChecks_div_congr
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
open ClauseBound ClauseBound.ParityChecks ClauseBound.ParityChecks.Count
open Finset Groundwork Groundwork.Prog PaddedDescent.F PaddedDescent.F.Mark PaddedDescent.F.Eval ClauseBound.Alg ClauseBound.TopN ClauseBound.TopN.EvalW _root_.ParityChecks
variable (hE : StEvW) (hSh : StShape) {Idx : Type} [Enc Idx] (S : Solver Idx) (ok : Idx → Prop) (hC : S.Correct ok) (k : ℕ) (pad : U) (i : Idx) (n Δ : ℕ) (ψ : Fml)
  (nb r i₀ β : ℕ) (hok : ok i) (hK : 2 ≤ S.K i) (hW : WfL k n [ψ]) (hocc : ∀ v, (occ ψ v).length ≤ Δ) (hmΔ : ψ.length ≤ Δ * n) (hnb : 2 ≤ nb)
  (hLD : n < 2 * (nb * LD Δ)) (hr : r ≤ 6 * n) (hcap : β - 1 + r ≤ 11 * n) (hFit : FitsOL S k i n Δ pad.length)
include hE hSh hC hok hK hW hocc hmΔ hnb hLD hr hcap hFit
namespace ClauseBound.ParityChecks.Count
theorem _root_.solution (hB : StBridgeB) (hA : StBridgeA) (hβ : 1 ≤ β) (hnbc : nb + 1 ≤ β - 1 + r) (hi₀ : i₀ ≤ β - 1 + r) :
    OrcOK (mkQ ψ nb r i₀ β) (Vof (n := n) ψ) (orcA S k pad i n Δ (mkQ ψ nb r i₀ β) ψ) (orcB S k pad i n Δ (mkQ ψ nb r i₀ β) ψ) := by
  intro Ls cur e hlt hLs hcur he hT
  have hlt' : Ls.length < r := hlt
  have hψ : ∀ C ∈ ψ, ∀ l ∈ C, l.1 < n := fun C hC' => (hW ψ (by simp) C hC').2.2
  have hall : ∀ L ∈ Ls ++ [cur], ChkOK ψ.length L := Num.all_ok (q := mkQ ψ nb r i₀ β) hLs hcur he
  have hlen : (Ls ++ [cur]).length ≤ r := by rw [List.length_append, List.length_singleton]; omega
  have hWf := wfC_pad hlen hall
  have eM : β - 1 + r + 1 = β + r := by omega
  constructor
  · have h1 := ev2 hE hSh S ok hC k pad i n Δ ψ nb r i₀ β hok hK hW hocc hmΔ hnb hLD hr hcap hFit Ls Ls.length hlt'.le hLs
      (tent_mono (lam_subset ψ.length Ls cur) hT) [1, -2] [nb + 1, 0] [nb + 1, β - 1 + r]
      (getD2 hnbc le_rfl)
    have h2 := hA n r nb (β - 1 + r) Ls.length ψ _ hψ hWf hlt'.le
    have e1 : ((Ls ++ [cur]) ++ List.replicate (r - (Ls ++ [cur]).length) []).take Ls.length = Ls := by
      rw [List.append_assoc, List.take_left']
      rfl
    unfold sumA at h2
    rw [e1, Lof_pad, eM] at h2
    change evW S k pad i n Δ (mkQ ψ nb r i₀ β) [1, -2] [nb + 1, 0] [nb + 1, β - 1 + r] [ψ, incL n ψ (Ls.take Ls.length) Ls.length] / 2 ^ r ≡ _ [ZMOD 2 ^ β]
    rw [List.take_length, h1]
    exact div_congr h2
  · intro i' hi'
    have hi'' : i' ≤ i₀ := hi'
    have h1 := ev3 hE hSh S ok hC k pad i n Δ ψ nb r i₀ β hok hK hW hocc hmΔ hnb hLD hr hcap hFit (Ls ++ [cur]) Ls.length e hlt'.le hall hT
      [1, -2, 1] [nb + 1, 0, i'] [nb + 1, β - 1 + r, i'] (getD3 hnbc le_rfl (hi''.trans hi₀))
    have h2 := hB n r nb (β - 1 + r) i' Ls.length e ψ _ hψ hWf hlt'
    unfold sumB at h2
    rw [incL_pad, Lof_pad, eM] at h2
    change evW S k pad i n Δ (mkQ ψ nb r i₀ β) [1, -2, 1] [nb + 1, 0, i'] [nb + 1, β - 1 + r, i'] [ψ, incL n ψ (Ls ++ [cur]) Ls.length, ψ.drop e] / 2 ^ r ≡ _ [ZMOD 2 ^ β]
    rw [h1]
    exact div_congr h2
end ClauseBound.ParityChecks.Count
