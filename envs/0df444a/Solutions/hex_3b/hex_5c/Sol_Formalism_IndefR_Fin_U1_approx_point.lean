-- Prove2me | solution 1 for Formalism.IndefR.Fin.U1.approx_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:26:07.630715+00:00
-- url     : https://prove2.me/submissions/ce1d3071-79d8-4427-92e3-26bf13c02c5c

import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_NormNatCastLtOne
import Definitions.hex_1b.hex_10.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SecondCharacterFact
import Theorems.hex_9a.hex_d2.Thm_Formalism_IndefR_Fin_U1_con_inf
import Theorems.hex_b2.hex_16.Thm_Formalism_IndefR_Fin_U1_con_fin
import Theorems.hex_24.hex_a9.Thm_Formalism_IndefR_Fin_U1_cayley_one
import Theorems.hex_94.hex_11.Thm_Formalism_IndefR_Fin_U1_cAq_eq
import Theorems.hex_1d.hex_47.Thm_Formalism_IndefR_Fin_U1_cBq_eq
import Theorems.hex_fa.hex_44.Thm_Formalism_IndefR_Fin_U1_compA_inf
import Theorems.hex_aa.hex_35.Thm_Formalism_IndefR_Fin_U1_compB_inf
import Theorems.hex_62.hex_6d.Thm_Formalism_IndefR_Fin_U1_compA_fin
import Theorems.hex_16.hex_01.Thm_Formalism_IndefR_Fin_U1_compB_fin
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3a.hex_1b.Thm_Formalism_IndefR_Fin_U1_loc_near
import Theorems.hex_d9.hex_d1.Thm_Formalism_IndefR_Fin_U1_mkU_val
import Theorems.hex_5f.hex_ef.Thm_Formalism_IndefR_Fin_U1_weakApprox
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
attribute [local simp] Formalism.IndefR.Fin.U1.mkU_val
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.InjectiveDecompositionAction NumberField IsDedekindDomain
  Topology Filter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {F : Type} [Field F] [NumberField F]
namespace Formalism.IndefR.Fin.U1
theorem _root_.solution (Δ : F) (hΔ : Δ ≠ 0) (a b : AF F) (hab : a * a - algebraMap F (AF F) Δ * (b * b) = 1)
    (ε : InfinitePlace F → ℝ) (hε : ∀ w, 0 < ε w) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ρ : HeightOneSpectrum (𝓞 F) → ℝ) (hρ : ∀ v, 0 < ρ v) :
    ∃ P R : F, P * P - Δ * (R * R) = 1 ∧
      (∀ w, ‖(a * algebraMap F (AF F) P + algebraMap F (AF F) Δ * (b * -algebraMap F (AF F) R)).1 w - 1‖ < ε w ∧
        ‖(a * -algebraMap F (AF F) R + b * algebraMap F (AF F) P).1 w‖ < ε w) ∧
      (∀ v ∈ S, ‖(a * algebraMap F (AF F) P + algebraMap F (AF F) Δ * (b * -algebraMap F (AF F) R)).2 v - 1‖ < ρ v ∧
        ‖(a * -algebraMap F (AF F) R + b * algebraMap F (AF F) P).2 v‖ < ρ v) := by
  have two_w : ∀ w : InfinitePlace F, (2 : w.Completion) ≠ 0 := fun w => by
    have := (algebraMap F w.Completion).injective.ne (two_ne_zero (α := F))
    rwa [map_ofNat, map_zero] at this
  have two_v : ∀ v : HeightOneSpectrum (𝓞 F), (2 : v.adicCompletion F) ≠ 0 := fun v => by
    have := (algebraMap F (v.adicCompletion F)).injective.ne (two_ne_zero (α := F))
    rwa [map_ofNat, map_zero] at this
  have hlocI : ∀ w : InfinitePlace F, ∃ p0 r0 : w.Completion, ∃ η > 0, ∀ p r : w.Completion,
      ‖p - p0‖ < η → ‖r - r0‖ < η →
        nrm (algebraMap F w.Completion Δ) p r ≠ 0 ∧
        ‖cAq (algebraMap F w.Completion Δ) (a.1 w) (b.1 w) p r - 1‖ < ε w ∧
        ‖cBq (algebraMap F w.Completion Δ) (a.1 w) (b.1 w) p r‖ < ε w := fun w =>
    loc_near (algebraMap F w.Completion Δ) (a.1 w) (b.1 w) (two_w w) ((map_ne_zero _).2 hΔ)
      (con_inf Δ a b hab w) (ε w) (hε w)
  choose pI rI ηI hηI hI using hlocI
  have hlocF : ∀ v : HeightOneSpectrum (𝓞 F), ∃ p0 r0 : v.adicCompletion F, ∃ η > 0,
      ∀ p r : v.adicCompletion F, ‖p - p0‖ < η → ‖r - r0‖ < η →
        nrm (algebraMap F (v.adicCompletion F) Δ) p r ≠ 0 ∧
        ‖cAq (algebraMap F (v.adicCompletion F) Δ) (a.2 v) (b.2 v) p r - 1‖ < ρ v ∧
        ‖cBq (algebraMap F (v.adicCompletion F) Δ) (a.2 v) (b.2 v) p r‖ < ρ v := fun v =>
    loc_near (algebraMap F (v.adicCompletion F) Δ) (a.2 v) (b.2 v) (two_v v) ((map_ne_zero _).2 hΔ)
      (con_fin Δ a b hab v) (ρ v) (hρ v)
  choose pF rF ηF hηF hF using hlocF
  obtain ⟨p, hpI, hpF⟩ := weakApprox S pI pF ηI hηI ηF hηF
  obtain ⟨r, hrI, hrF⟩ := weakApprox S rI rF ηI hηI ηF hηF
  have hN' : nrm Δ p r ≠ 0 := by
    intro h0
    obtain w0 := Classical.arbitrary (InfinitePlace F)
    have h1 := (hI w0 _ _ (hpI w0) (hrI w0)).1
    have e : nrm (algebraMap F w0.Completion Δ) (algebraMap F w0.Completion p) (algebraMap F w0.Completion r) =
        algebraMap F w0.Completion (nrm Δ p r) := by
      simp only [nrm, map_sub, map_mul]
    rw [e, h0, map_zero] at h1
    exact h1 rfl
  refine ⟨(p * p + Δ * (r * r)) / nrm Δ p r, (2 * p * r) / nrm Δ p r, cayley_one Δ p r hN', fun w => ?_,
    fun v hv => ?_⟩
  · rw [compA_inf, compB_inf, cAq_eq (algebraMap F w.Completion) Δ p r, cBq_eq (algebraMap F w.Completion) Δ p r]
    obtain ⟨-, h2, h3⟩ := hI w _ _ (hpI w) (hrI w)
    exact ⟨h2, h3⟩
  · rw [compA_fin, compB_fin, cAq_eq (algebraMap F (v.adicCompletion F)) Δ p r,
      cBq_eq (algebraMap F (v.adicCompletion F)) Δ p r]
    obtain ⟨-, h2, h3⟩ := hF v _ _ (hpF v hv) (hrF v hv)
    exact ⟨h2, h3⟩
end Formalism.IndefR.Fin.U1
