-- Prove2me | solution 1 for Formalism.L2.mrayRay_of_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:10:25.362947+00:00
-- url     : https://prove2.me/submissions/df949df0-cc3e-48c0-9c65-627c24afac8a

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_8d.hex_37.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_IrreducibilityOfTheoremThree
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_5e.hex_5a.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsLabWD
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_b3.hex_b7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_GlobalDatumRegularityOfTypesCompatibility
import Theorems.hex_1e.hex_71.Thm_Formalism_L2_splitsIn_mrayC_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.L2.Host.restr_apply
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
open Formalism.BasicNotions Formalism.MainNotions.N NumberField Polynomial
open Formalism Formalism.L2
open Formalism.L2.NT Formalism.L2.Host
variable (D : D7)
variable {D}
variable {jE : D.host.E →+* Qb}
namespace Formalism.L2
theorem _root_.solution (T : NormalizedTypesCompatibility D jE) (hC : RayCFT (KQbar D jE) (D.host.QS * D.host.q * D.host.d))
    (a : ℕ) (ha : 1 ≤ a) : Formalism.MainNotions.ArithmeticCylinders.MrayRay D a := by
  rintro p hp ⟨π, hπK, hpp, hπ1⟩
  rw [← splitsIn_mrayC_iff T]
  have hcond : D.ntypes.cond = D.host.QS * D.host.q * D.host.d := rfl
  refine hC.2.2 p ⟨hp, jE π, ⟨π, hπK, rfl⟩,
    (NumberField.RingOfIntegers.isIntegral_coe π).map jE.toIntAlgHom, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hπ1
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    set N : Qb := ((D.host.QS * D.host.q * D.host.d : ℕ) : Qb) with hN
    have hc' : jE (algebraMap (𝓞 D.host.E) D.host.E c) * N ^ (b + 1) =
        jE (algebraMap (𝓞 D.host.E) D.host.E π) - 1 := by
      have h1 := congrArg (fun x : 𝓞 D.host.E => jE (algebraMap (𝓞 D.host.E) D.host.E x)) hc
      simp only [map_mul, map_sub, map_one, map_pow, map_natCast, Nat.cast_pow] at h1
      rw [hcond] at h1
      rw [hN]
      exact_mod_cast h1
    have e0 : algebraMap (𝓞 D.host.E) D.host.E π = (π : D.host.E) := rfl
    rw [e0] at hc'
    have hci : IsIntegral ℤ (jE (algebraMap (𝓞 D.host.E) D.host.E c)) :=
      ((RingOfIntegers.isIntegral c).algebraMap).map jE.toIntAlgHom
    by_cases h0 : N = 0
    · rw [h0, div_zero]
      exact isIntegral_zero
    · have e : (jE (π : D.host.E) - 1) / N = jE (algebraMap (𝓞 D.host.E) D.host.E c) * N ^ b := by
        rw [← hc', div_eq_iff h0]
        ring
      rw [e]
      have hNi : IsIntegral ℤ N := by
        rw [hN, ← map_natCast (algebraMap ℤ Qb)]
        exact isIntegral_algebraMap
      exact hci.mul (hNi.pow b)
  · haveI : IsAlgClosure ℚ Qb := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
    haveI : Normal ℚ Qb := IsAlgClosure.normal ℚ Qb
    letI : Algebra D.host.E Qb := jE.toAlgebra
    haveI : IsScalarTower ℚ D.host.E Qb := IsScalarTower.of_algebraMap_eq fun x =>
      congrFun (congrArg DFunLike.coe (Subsingleton.elim (algebraMap ℚ Qb)
        ((algebraMap D.host.E Qb).comp (algebraMap ℚ D.host.E)))) x
    refine ⟨(D.host.conj : D.host.E →ₐ[ℚ] D.host.E).liftNormal Qb, ?_⟩
    have hσ := AlgHom.liftNormal_commutes (D.host.conj : D.host.E →ₐ[ℚ] D.host.E) Qb (π : D.host.E)
    have e1 : (algebraMap D.host.E Qb) = jE := rfl
    rw [e1] at hσ
    rw [hσ, ← map_mul]
    change jE ((π : D.host.E) * D.host.conj (π : D.host.E)) = (p : Qb)
    rw [hpp, map_natCast]
end Formalism.L2
