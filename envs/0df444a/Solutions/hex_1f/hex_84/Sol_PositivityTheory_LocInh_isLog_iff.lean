-- Prove2me | solution 1 for PositivityTheory.LocInh.isLog_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:08:11.336489+00:00
-- url     : https://prove2.me/submissions/50d93bb9-5bf9-4231-8820-ec99af5866f9

import Mathlib
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Theorems.hex_b1.hex_98.Thm_P2M_PositivityTheory_LocInh__D_aD_c0e04afa3cc2
import Theorems.hex_18.hex_ce.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_eq_zero_of_forall_mem_maximalIdeal_pow
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_0e.hex_20.Thm_GroundTheory_PAdicHodge_fontaineT_sub_sum_mem
import Theorems.hex_b1.hex_28.Thm_GroundTheory_PAdicHodge_muBdR_eq
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
import Theorems.hex_56.hex_64.Thm_PositivityTheory_LocInh_frob_ainfMap_teich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution (ε : OCb l) (y : Per6.BdRp l) : Per6.IsLog l ε y ↔
    ∃ h : PreTilt.untilt (Per6.tiltMap l ε) = 1, y = fontaineT (Per6.tiltMap l ε) h := by
  have e : Per6.aD l (WittVector.teichmuller l ε) - 1 = muBdR l (Per6.tiltMap l ε) := by
    rw [muBdR_eq, ← frob_ainfMap_teich]
    rfl
  have hm : RingHom.ker (Per6.θD l) = IsLocalRing.maximalIdeal (Per6.BdRp l) :=
    (IsPerfectoidField.maximalIdeal_bDeRhamPlus (K := ℂ_[l]) (p := l)).symm
  unfold Per6.IsLog
  rw [e]
  constructor
  · intro h
    have h1 := h 1
    have h2 := h 2
    simp only [Finset.Ico_self, Finset.sum_empty, sub_zero, pow_one] at h1
    have h3 : y - muBdR l (Per6.tiltMap l ε) ∈ RingHom.ker (Per6.θD l) := by
      have h4 := Ideal.pow_le_self two_ne_zero h2
      simpa using h4
    have h5 : Per6.θD l (muBdR l (Per6.tiltMap l ε)) = 0 := by
      rw [RingHom.mem_ker] at h1 h3
      rw [map_sub, h1, zero_sub, neg_eq_zero] at h3
      exact h3
    have hε : PreTilt.untilt (Per6.tiltMap l ε) = 1 := by
      rw [← e, map_sub, map_one, θD_aD, frob_ainfMap_teich, WittVector.fontaineTheta_teichmuller,
        sub_eq_zero] at h5
      exact Subtype.ext h5
    refine ⟨hε, sub_eq_zero.1 (IsPerfectoidField.eq_zero_of_forall_mem_maximalIdeal_pow fun n => ?_)⟩
    have h6 := h n
    rw [hm] at h6
    have h7 := sub_mem h6 (fontaineT_sub_sum_mem hε n)
    rwa [sub_sub_sub_cancel_right] at h7
  · rintro ⟨hε, rfl⟩ n
    rw [hm]
    exact fontaineT_sub_sum_mem hε n
end PositivityTheory.LocInh
