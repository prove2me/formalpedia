-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.NOf.nofib_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:32:56.702945+00:00
-- url     : https://prove2.me/submissions/3845bcfd-d96c-4ef0-8d8d-b044882febd0

import Mathlib
import Definitions.hex_73.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ThetaIntMem
import Definitions.hex_1e.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibAsm
import Definitions.hex_90.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibFibC
import Theorems.hex_57.hex_14.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_embVHom_injective
import Theorems.hex_49.hex_44.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_mem_closure_embV
import Theorems.hex_fd.hex_ad.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Gp_mem
import Theorems.hex_10.hex_99.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_aaLb_inW
import Theorems.hex_fe.hex_83.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_entry_rel
import Theorems.hex_e8.hex_cf.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_iP_comm
import Theorems.hex_67.hex_74.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_im_inj
import Theorems.hex_4b.hex_59.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_imblk
import Theorems.hex_a3.hex_50.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_inW_sub
import Theorems.hex_1d.hex_56.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_kblk
import Theorems.hex_37.hex_af.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_mem_cl_im
import Theorems.hex_83.hex_de.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_mem_cl_row
import Theorems.hex_e2.hex_76.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_nofib_of_fibQ
import Theorems.hex_1c.hex_0f.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_rblk
import Theorems.hex_07.hex_39.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_rowV_inj
import Theorems.hex_90.hex_7f.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_rowV_sub
import Theorems.hex_80.hex_4e.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_star_mem_iP
import Theorems.hex_ec.hex_d7.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_theta_int_mem
import Theorems.hex_67.hex_ab.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_xblk
import Theorems.hex_d4.hex_b1.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_xiA_conj
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Matrix
namespace Formalism.L2.SG.Pf.NcReal.JX.NOf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem fibQ_holds : FibQ := by
  intro D X u X0 xs M hok
  have hup := hok.1
  have hd := hok.2.1
  have hW := hok.2.2.1
  constructor
  · intro h

    have hX : ∀ b a : Fin D.R.rS, b < a → X0 b a ∈ iQ D b a := by
      intro b a hba
      have h1 := h (Sum.inl (Sum.inl ⟨(b, a), hba⟩))
      rw [xblk] at h1
      simp only [cLat] at h1
      obtain ⟨t, ht, hte⟩ := (CovB.mem_closure_embV X _ _).1 h1
      have : t = X0 b a := CovB.embVHom_injective X hte
      rw [← this]; exact ht

    have hR : ∀ b, xs b ∈ aaLb X b := by
      intro b
      have h1 := h (Sum.inl (Sum.inr b))
      rw [rblk] at h1
      simp only [cLat] at h1
      obtain ⟨y, hy, hye⟩ := (mem_cl_row X u b _).1 h1
      have hz : rowV X u (xs b - y) = 0 := by rw [rowV_sub, hye, sub_self]
      have := rowV_inj X u _ (inW_sub (hW b) (aaLb_inW X hy)) hz
      rw [sub_eq_zero] at this
      rw [this]; exact hy
    have hG := Gp_mem X X0 xs hup hd hX hR
    refine ⟨hX, hR, ?_⟩

    have hMu : ∀ b a : Fin D.R.rS, b < a → M b a ∈ iP D b a := by
      intro b a hba
      have h1 := h (Sum.inr (Sum.inl ⟨(b, a), hba⟩))
      rw [kblk X u hok] at h1
      simp only [cLat] at h1
      obtain ⟨t, ht, hte⟩ := (CovB.mem_closure_embV X _ _).1 h1
      have : t = M b a := CovB.embVHom_injective X hte
      rw [← this]; exact ht
    intro b a
    rcases lt_trichotomy b a with hba | hba | hba
    · exact hMu b a hba
    · subst hba
      have h1 := h (Sum.inr (Sum.inr b))
      rw [imblk X u hok] at h1
      obtain ⟨t, ht, htc, hte⟩ := (mem_cl_im X u b _).1 h1
      have hteq : t = xiA X0 xs M b := im_inj X htc (xiA_conj X hok b) fun v => congrFun hte v
      have hxi : xiA X0 xs M b ∈ iP D b b := by rw [← hteq]; exact ht
      have e : M b b = xiA X0 xs M b - Gp D X0 xs b b * theta D := by unfold xiA; ring
      rw [e]
      exact Submodule.sub_mem _ hxi (theta_int_mem (hG b b))
    · have e := entry_rel X hok b a
      have e2 : M b a = -Gp D X0 xs b a - star (M a b) := by rw [← e]; ring
      rw [e2]
      refine Submodule.sub_mem _ (Submodule.neg_mem _ (hG b a)) ?_
      have hab : M a b ∈ iP D b a := by rw [iP_comm]; exact hMu a b hba
      exact star_mem_iP hab
  · rintro ⟨hX, hR, hM⟩
    have hG := Gp_mem X X0 xs hup hd hX hR
    intro p
    rcases p with ((p | b) | (p | a))
    · rw [xblk]
      simp only [cLat]
      exact (CovB.mem_closure_embV X _ _).2 ⟨X0 p.1.1 p.1.2, hX _ _ p.2, rfl⟩
    · rw [rblk]
      simp only [cLat]
      exact (mem_cl_row X u b _).2 ⟨xs b, hR b, rfl⟩
    · rw [kblk X u hok]
      simp only [cLat]
      exact (CovB.mem_closure_embV X _ _).2 ⟨M p.1.1 p.1.2, hM _ _, rfl⟩
    · rw [imblk X u hok]
      refine (mem_cl_im X u a _).2 ⟨xiA X0 xs M a, ?_, xiA_conj X hok a, rfl⟩
      exact Submodule.add_mem _ (hM a a) (theta_int_mem (hG a a))
end Formalism.L2.SG.Pf.NcReal.JX.NOf
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf
theorem solution : Formalism.L2.SG.Pf.NcReal.JX.NOfib := by
  exact nofib_of_fibQ fibQ_holds
