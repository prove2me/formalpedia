-- Prove2me | solution 1 for PI.VolStabS.volAA_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:49:01.086406+00:00
-- url     : https://prove2.me/submissions/2ce9c155-0e44-485b-bd00-371933bcc4f3

import Mathlib
import Definitions.hex_f4.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensVolC
import Definitions.hex_69.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensVol
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bf.hex_29.Thm_PI_VolStabS_PositiveNearLattice_isClopen_latV
import Theorems.hex_68.hex_47.Thm_PI_VolStabS_PositiveNearLattice_isCompact_latV
import Theorems.hex_3d.hex_fa.Thm_PI_VolStabS_SdUniqW_BR_add
import Theorems.hex_a4.hex_7e.Thm_PI_VolStabS_SdUniqW_pairHerm_add
import Theorems.hex_4a.hex_5e.Thm_PI_VolStabS_SdUniqW_psiV_add
import Theorems.hex_1d.hex_03.Thm_PI_VolStabS_VolAAW_ann_eq
import Theorems.hex_2d.hex_aa.Thm_PI_VolStabS_VolAAW_ev_dual
import Theorems.hex_b7.hex_68.Thm_PI_VolStabS_VolAAW_ev_dualH
import Theorems.hex_b8.hex_99.Thm_PI_VolStabS_VolAAW_isCompact_hermO
import Theorems.hex_83.hex_07.Thm_PI_VolStabS_VolAAW_smul_hermO
import Theorems.hex_be.hex_98.Thm_PI_VolStabS_VolAAW_smul_latV
import Theorems.hex_60.hex_78.Thm_PI_VolStabS_VolAAW_vol_one_of_ann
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
noncomputable section
open PI PI.VolStabS
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.AdicCompletionValuation
  PI.VolFromSW SdUniqW PositiveNearLattice SdDualW VolAAW
namespace PI.VolStabS
theorem _root_.solution (hC : CondAA) : VolAA := by
  intro F E _ _ _ _ _ σ hCM M J hJ _ _ a _ _ X0 hT _ ψ hψ d b
  haveI : FiniteDimensional F E := Module.finite_of_finrank_eq_succ hCM.2.2.1

  have hσσ : ∀ x, σ (σ x) = x := by
    intro x
    let τ : E →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := E) (M := ℂ)).toRingHom
    apply τ.injective
    rw [hCM.2.2.2 τ, hCM.2.2.2 τ, star_star]
  filter_upwards [hC F ψ hψ, ev_dual b σ hσσ J hJ.2 (a := a), ev_dualH b σ hσσ a]
    with v hv hL hH

  haveI : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  haveI : SecondCountableTopology (Fv F v) := by
    haveI : TopologicalSpace.SeparableSpace (Fv F v) :=
      ⟨⟨_, Set.countable_range (algebraMap F (Fv F v)),
        HeightOneSpectrum.denseRange_algebraMap (K := F) (v := v)⟩⟩
    exact UniformSpace.secondCountable_of_separable _
  constructor
  ·
    intro μv hμ
    have hA : ann (fun X Y => psiV F ψ v (BR (Fv F v) σ J X Y))
        ((latSub b v a M : AddSubgroup _) : Set (Fin a → Fin M → Fv F v ⊗[F] E)) =
        (latSub b v a M : Set (Fin a → Fin M → Fv F v ⊗[F] E)) :=
      ann_eq v (psiV F ψ v) (BR (Fv F v) σ J) (latV (M := M) (n := a) b v) hv
        (smul_latV b v σ J) hL
    exact vol_one_of_ann hμ
      (fun X T Y => by simp only [BR_add, psiV_add]) (latSub b v a M)
      (isCompact_latV b v a M) (isClopen_latV b v a M).isOpen hA
  ·
    intro νv hν
    have hA : ann (fun S T => psiV F ψ v (pairHerm (Fv F v) σ a S T))
        (hermO b v σ a : Set (HermR (Fv F v) σ a)) = hermO b v σ a :=
      ann_eq v (psiV F ψ v) (pairHerm (Fv F v) σ a) _ hv (smul_hermO b v σ a) hH
    exact vol_one_of_ann hν
      (fun S T U => by simp only [pairHerm_add, psiV_add]) (hermO b v σ a)
      (isCompact_hermO b v σ a).1 (isCompact_hermO b v σ a).2 hA
end PI.VolStabS
