-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.idempotent_acts_trivially_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:19:23.819861+00:00
-- url     : https://prove2.me/submissions/ca5f719a-c0a2-4262-9407-630970939bba

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_94.hex_bc.Thm_Formalism_MainNotions_PrimeDegreeVariant_Ten_alg_eGood
import Theorems.hex_a6.hex_81.Thm_Formalism_MainNotions_PrimeDegreeVariant_Ten_monicOf_inj
import Theorems.hex_e8.hex_28.Thm_Formalism_MainNotions_PrimeDegreeVariant_Ten_ESer_sum
import Theorems.hex_b1.hex_50.Thm_Formalism_MainNotions_PrimeDegreeVariant_Ten_e0_eq
import Theorems.hex_25.hex_27.Thm_Formalism_MainNotions_PrimeDegreeVariant_Ten_atPlace_eq
import Theorems.hex_90.hex_27.Thm_Formalism_CyclotomicNorms_Sqf_monicOf_coeffs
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open NumberField IsDedekindDomain
attribute [local instance] finiteLevelGroupFintype
attribute [instance] GSp.nacg GSp.ips GSp.fd
attribute [instance] Prov.nacgEE Prov.ipsEE Prov.fdEE
variable {D : D7} {X : BaseLevelRowSide D}
attribute [local instance] Formalism.MainNotions.PrimeDegreeVariant.factG
attribute [local instance] Formalism.MainNotions.PrimeDegreeVariant.neZeroG
open Ten
namespace Formalism.MainNotions.PrimeDegreeVariant
theorem _root_.solution (Y : Prov D X) (hE : IdempotentGoodTypeCond Y) : ExponentBlockSplitting Y := by
  classical
  obtain ⟨Pi, sp, sup, htop, hT⟩ := hE
  have hfix : ∀ P, D.ntypes.goodTuple (sup P) → ∀ F ∈ sp P, Y.actEE.asAlgebraHom D.ntypes.e0 F = F := by
    intro P hP F hF
    let lab : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), Fin D.R.r → ZMod (D.host.g kv.1) :=
      fun kv i => (sup P kv.1 kv.2).coeff i
    have hlab : ∀ kv, Formalism.CyclotomicNorms.monicOf (lab kv) = sup P kv.1 kv.2 := fun kv =>
      Formalism.CyclotomicNorms.Sqf.monicOf_coeffs _ ((hP kv.1).1.1 kv.2).1 ((hP kv.1).1.1 kv.2).2.1
    rw [e0_eq]
    refine alg_eGood (ESer D) (goodVec D) (fun _ _ => D.ntypes.eSer_idem _ _) (ESer_sum D)
      Y.actEE.asAlgebraHom F lab ?_ ?_
    · rintro ⟨k, v⟩ p hp
      by_contra hne
      have h1 := hT P k v (Formalism.CyclotomicNorms.monicOf p) ⟨F, hF, by rw [atPlace_eq]; exact hne⟩
      exact hp (monicOf_inj _ _ ((hlab ⟨k, v⟩).trans h1).symm)
    · have h2 : (fun k v => Formalism.CyclotomicNorms.monicOf (lab ⟨k, v⟩)) = sup P := by
        funext k v
        exact hlab ⟨k, v⟩
      show D.ntypes.goodTuple _
      rw [h2]
      exact hP
  have hle : (⨆ P ∈ {P | D.ntypes.goodTuple (sup P)}, sp P) ≤
      LinearMap.ker (Y.actEE.asAlgebraHom D.ntypes.e0 - 1) :=
    iSup₂_le fun P hP F hF => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, hfix P hP F hF]
      simp
  refine LinearMap.ext fun y => ?_
  have hy : y ∈ LinearMap.ker (Y.actEE.asAlgebraHom D.ntypes.e0 - 1) := hle (by rw [htop]; exact Submodule.mem_top)
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hy
  exact hy
end Formalism.MainNotions.PrimeDegreeVariant
