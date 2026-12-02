-- Prove2me | solution 1 for Formalism.L2.G.Pend.wq_mem_ratSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:15:09.975067+00:00
-- url     : https://prove2.me/submissions/16962fa0-f708-41c5-bf3e-c0aef077e7e7

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Theorems.hex_61.hex_f5.Thm_Formalism_L2_G_Pend_mem_ratSub
import Theorems.hex_9a.hex_6a.Thm_Formalism_L2_G_Pend_C_mem_ratSub
import Theorems.hex_3e.hex_b2.Thm_Formalism_L2_G_Pend_X_mem_ratSub
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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



set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p}
namespace Formalism.L2.G.Pend
theorem _root_.solution {W : WeierstrassCurve ℂ_[p]} {wq : PowerSeries ℂ_[p]} (hW : IsWq W wq)
    (h1 : W.a₁ ∈ Wp p) (h2 : W.a₂ ∈ Wp p) (h3 : W.a₃ ∈ Wp p) (h4 : W.a₄ ∈ Wp p) (h6 : W.a₆ ∈ Wp p) :
    wq ∈ ratSub p := by
  rw [mem_ratSub]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    choose! b hb using ih
    set wn : PowerSeries ℂ_[p] := PowerSeries.mk fun m => if m < n then PowerSeries.coeff m wq else 0 with hwn_def
    have hwn : wn ∈ ratSub p := mem_ratSub.2 fun m => by
      rw [hwn_def, PowerSeries.coeff_mk]
      split_ifs with h
      · exact ⟨b m, hb m h⟩
      · exact ⟨0, map_zero _⟩
    have hd : (PowerSeries.X : PowerSeries ℂ_[p]) ^ n ∣ wq - wn := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      rw [map_sub, hwn_def, PowerSeries.coeff_mk, if_pos hm, sub_self]
    obtain ⟨r, hr⟩ := hd
    let c := algebraMap ℂ_[p] (PowerSeries ℂ_[p])
    let Φ : PowerSeries ℂ_[p] → PowerSeries ℂ_[p] := fun w =>
      1 + c W.a₁ * PowerSeries.X * w + c W.a₂ * PowerSeries.X ^ 2 * w + c W.a₃ * PowerSeries.X ^ 3 * w ^ 2 +
        c W.a₄ * PowerSeries.X ^ 4 * w ^ 2 + c W.a₆ * PowerSeries.X ^ 6 * w ^ 3
    have hΦ : wq = Φ wq := hW
    have e1 : Φ wq - Φ wn = PowerSeries.X * (wq - wn) * (c W.a₁ + c W.a₂ * PowerSeries.X +
        c W.a₃ * PowerSeries.X ^ 2 * (wq + wn) + c W.a₄ * PowerSeries.X ^ 3 * (wq + wn) +
        c W.a₆ * PowerSeries.X ^ 5 * (wq ^ 2 + wq * wn + wn ^ 2)) := by
      simp only [Φ]
      ring
    have e2 : PowerSeries.coeff n (Φ wq - Φ wn) = 0 := by
      rw [e1, hr]
      have : ∀ Q : PowerSeries ℂ_[p], PowerSeries.X * (PowerSeries.X ^ n * r) * Q = PowerSeries.X ^ (n + 1) * (r * Q) := by
        intro Q
        ring
      rw [this, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
    have e3 : PowerSeries.coeff n wq = PowerSeries.coeff n (Φ wn) := by
      rw [map_sub, sub_eq_zero] at e2
      rw [← e2, ← hΦ]
    have hmem : Φ wn ∈ ratSub p := by
      have hX := X_mem_ratSub (p := p)
      simp only [Φ]
      exact Subring.add_mem _ (Subring.add_mem _ (Subring.add_mem _ (Subring.add_mem _ (Subring.add_mem _ (Subring.one_mem _)
        (Subring.mul_mem _ (Subring.mul_mem _ (C_mem_ratSub h1) hX) hwn))
        (Subring.mul_mem _ (Subring.mul_mem _ (C_mem_ratSub h2) (Subring.pow_mem _ hX 2)) hwn))
        (Subring.mul_mem _ (Subring.mul_mem _ (C_mem_ratSub h3) (Subring.pow_mem _ hX 3)) (Subring.pow_mem _ hwn 2)))
        (Subring.mul_mem _ (Subring.mul_mem _ (C_mem_ratSub h4) (Subring.pow_mem _ hX 4)) (Subring.pow_mem _ hwn 2)))
        (Subring.mul_mem _ (Subring.mul_mem _ (C_mem_ratSub h6) (Subring.pow_mem _ hX 6)) (Subring.pow_mem _ hwn 3))
    rw [e3]
    exact mem_ratSub.1 hmem n
end Formalism.L2.G.Pend
