-- Prove2me | solution 1 for PI.EntAtD.W.Br.binom_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:17:17.047758+00:00
-- url     : https://prove2.me/submissions/71b426b0-4595-4162-a2f4-e8c062f8fd9b

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_32.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_Bridge
import Theorems.hex_08.hex_2e.Thm_PI_EntAtD_W_Br_up_apply_false
import Theorems.hex_6d.hex_66.Thm_PI_EntAtD_W_Br_up_apply_true
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
noncomputable section
open scoped BigOperators
open Classical
namespace PI.EntAtD.W
open PI.EntAtD
namespace Br
variable {H : Type} {N0 N1 : ℕ}
variable [Fintype H]
private theorem finsupp_le_apply_of_le {c d : ZV H N0 N1 →₀ ℕ} (h : c ≤ d) (x : ZV H N0 N1) : c x ≤ d x := by
  first
    | exact h x
    | exact Finsupp.le_def.1 h x
private theorem up_zF (κ : ZV H N0 N1 →₀ ℕ) (t : H) (a : Fin N0) (b : Fin N1) :
    up κ t a b (zF t a b) = κ (zF t a b) + 1 := by
  rw [up_apply_false, if_pos rfl]
private theorem up_zT (κ : ZV H N0 N1 →₀ ℕ) (t : H) (a : Fin N0) (b : Fin N1) :
    up κ t a b (zT t a b) = κ (zT t a b) + 1 := by
  rw [up_apply_true, if_pos rfl]
private theorem succ_mul_succ_mul_mul_eq_of_mul_succ_eq (x y A A0 B B0 R d1 d2 : ℕ) (e1 : A * (x + 1) = A0 * d1) (e2 : B * (y + 1) = B0 * d2) :
    (y + 1) * (x + 1) * (A * (B * R)) = A0 * (B0 * R) * d1 * d2 := by
  calc (y + 1) * (x + 1) * (A * (B * R)) = (A * (x + 1)) * (B * (y + 1)) * R := by ring
    _ = (A0 * d1) * (B0 * d2) * R := by rw [e1, e2]
    _ = A0 * (B0 * R) * d1 * d2 := by ring
variable [DecidableEq H]
end Br
end PI.EntAtD.W
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.EntAtD PI.EntAtD.W
open PI.EntAtD
open PI.EntAtD.W.Br
variable {H : Type} {N0 N1 : ℕ}
variable [Fintype H]
namespace PI.EntAtD.W.Br
theorem _root_.solution {c κ : ZV H N0 N1 →₀ ℕ} {t : H} {a : Fin N0} {b : Fin N1} (hle : up κ t a b ≤ c) :
    (κ (zT t a b) + 1) * (κ (zF t a b) + 1) * binomF c (up κ t a b) =
      binomF c κ * ((c - κ) (zF t a b)) * ((c - κ) (zT t a b)) := by
  have hleF : κ (zF t a b) + 1 ≤ c (zF t a b) := by
    have h := finsupp_le_apply_of_le hle (zF t a b)
    rwa [up_zF] at h
  have hleT : κ (zT t a b) + 1 ≤ c (zT t a b) := by
    have h := finsupp_le_apply_of_le hle (zT t a b)
    rwa [up_zT] at h
  have hne : zT t a b ≠ zF t a b := by simp [zF, zT]
  have hF : zF t a b ∈ c.support := Finsupp.mem_support_iff.2 (by omega)
  have hT : zT t a b ∈ c.support.erase (zF t a b) :=
    Finset.mem_erase.2 ⟨hne, Finsupp.mem_support_iff.2 (by omega)⟩
  have hrest : ∀ v ∈ (c.support.erase (zF t a b)).erase (zT t a b),
      (c v).choose (up κ t a b v) = (c v).choose (κ v) := by
    intro v hv
    have hvT := Finset.ne_of_mem_erase hv
    have hvF := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)
    simp only [up, Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hvF), if_neg (Ne.symm hvT),
      add_zero]
  unfold binomF
  rw [← Finset.mul_prod_erase c.support (fun v => (c v).choose (up κ t a b v)) hF,
    ← Finset.mul_prod_erase _ (fun v => (c v).choose (up κ t a b v)) hT,
    ← Finset.mul_prod_erase c.support (fun v => (c v).choose (κ v)) hF,
    ← Finset.mul_prod_erase _ (fun v => (c v).choose (κ v)) hT,
    Finset.prod_congr rfl hrest]
  try dsimp only
  rw [up_zF, up_zT, Finsupp.tsub_apply, Finsupp.tsub_apply]
  exact succ_mul_succ_mul_mul_eq_of_mul_succ_eq _ _ _ _ _ _ _ _ _ (Nat.choose_succ_right_eq _ _) (Nat.choose_succ_right_eq _ _)
end PI.EntAtD.W.Br
