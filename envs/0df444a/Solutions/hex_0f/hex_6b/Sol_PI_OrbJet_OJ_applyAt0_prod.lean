-- Prove2me | solution 1 for PI.OrbJet.OJ.applyAt0_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:51:54.993863+00:00
-- url     : https://prove2.me/submissions/d61a949f-cb8f-4e70-8da3-353afe9b5bde

import Definitions.hex_da.hex_a6.Def_Formalism_PeriodIntegrals_OrbJetBase
import Definitions.hex_f7.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetMul
import Theorems.hex_99.hex_0b.Thm_PI_OrbJet_OJ_SerIn_mono
import Theorems.hex_47.hex_f5.Thm_PI_OrbJet_OJ_applyAt0_one_one
import Theorems.hex_fa.hex_ac.Thm_PI_OrbJet_OJ_applyAt0_mul
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
noncomputable section
open scoped BigOperators
open Classical
open PI PI.OrbJet PI.OrbJet.OJ
variable {Lt : Type} [Fintype Lt] [DecidableEq Lt] {N0 N1 : ℕ} (l : ℕ) [Fact l.Prime]
namespace PI.OrbJet.OJ
theorem _root_.solution {Ω : Type*} (s : Finset Ω) (A : Ω → Set Lt) (hA : (s : Set Ω).PairwiseDisjoint A)
    (T : Ω → MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]) (P : Ω → MvPolynomial (XZ Lt N0 N1) ℤ)
    (hT : ∀ ω ∈ s, SerIn {v | v.1 ∈ A ω} (T ω))
    (hP : ∀ ω ∈ s, P ω ∈ MvPolynomial.supported ℤ (xzLetter ⁻¹' A ω)) :
    applyAt0 N0 N1 l (∏ ω ∈ s, T ω) (∏ ω ∈ s, P ω) = ∏ ω ∈ s, applyAt0 N0 N1 l (T ω) (P ω) := by
  induction s using Finset.induction_on with
  | empty => simpa using applyAt0_one_one (Lt := Lt) (N0 := N0) (N1 := N1) l
  | insert a s ha ih =>
    have hA' : (s : Set Ω).PairwiseDisjoint A := hA.subset (by simp)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have hdis : Disjoint (A a) (⋃ ω ∈ s, A ω) := by
      rw [Set.disjoint_iUnion₂_right]
      intro ω hω
      exact hA (by simp) (by simp [hω]) (fun h => ha (h ▸ hω))
    have hTs : SerIn {v : Lt × Fin N0 × Fin N1 | v.1 ∈ ⋃ ω ∈ s, A ω} (∏ ω ∈ s, T ω) :=
      SerIn.prod s fun ω hω => SerIn.mono (S := {v : Lt × Fin N0 × Fin N1 | v.1 ∈ A ω})
        (fun v hv => (Set.mem_iUnion₂.2 ⟨ω, hω, hv⟩ : v.1 ∈ ⋃ ω ∈ s, A ω)) (hT ω (by simp [hω]))
    rw [applyAt0_mul l hdis (hT a (by simp)) hTs
      (hP a (by simp))
      (Subalgebra.prod_mem _ fun ω hω => MvPolynomial.supported_mono
        (fun v (hv : xzLetter v ∈ A ω) => show xzLetter v ∈ ⋃ ω ∈ s, A ω from
          Set.mem_iUnion₂.2 ⟨ω, hω, hv⟩) (hP ω (by simp [hω])))]
    rw [ih hA' (fun ω hω => hT ω (by simp [hω])) (fun ω hω => hP ω (by simp [hω]))]
end PI.OrbJet.OJ
