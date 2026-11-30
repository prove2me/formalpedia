-- Prove2me | solution 1 for GlobalTheory.HOneTwoLevel.hOneTwo_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:46:33.874901+00:00
-- url     : https://prove2.me/submissions/fb307ac4-ac5e-4ba9-8d30-f4fe009005fe

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_c6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalCohomologyVanishesTameInertiaNoFixedStatement
import Definitions.hex_0a.hex_47.Def_Formalism_SharpRestriction_LevelLetterCocycles_CohomologyScalarsVanish_PfCohScalarsVanish
import Definitions.hex_2b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_H1H2LocalDuality
import Theorems.hex_b1.hex_da.Thm_GlobalTheory_HOneTwoLevel_resFin
import Theorems.hex_a8.hex_7f.Thm_GlobalTheory_HOneTwoLevel_resChar
import Theorems.hex_09.hex_7b.Thm_GlobalTheory_HOneTwoLevel_chiEpsBar_open
import Theorems.hex_a1.hex_7c.Thm_GlobalTheory_HOneTwoLevel_contAction_of_open
import Theorems.hex_5f.hex_6d.Thm_GlobalTheory_HOneTwoLevel_twist_sub_bijective
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_9b.hex_7d.Thm_Formalism_MainNotions_N_CohomologyScalarsVanish_cohScalarsVanish
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ea.hex_de.Thm_Formalism_MainNotions_SumRepresentations_twisted_character_at_frobenius
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_08.hex_df.Thm_GlobalTheory_T_localCohomology_vanishes_tame_inertia_no_fixed
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_15.hex_9b.Thm_ReciprocityTheory_Gal_Ine_le_Dec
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open GlobalTheory GlobalTheory.HOneTwoLevel
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
namespace GlobalTheory.HOneTwoLevel
theorem _root_.solution : LocalFiniteness → LocalTateDuality → LocalEulerChar → ∀ D : D7, HOneTwo D := by
  intro hF hT hE D i rb w hwS hrb hnr e
  have hw : w ∉ placesOver D.host.E (D.nd.l i) := D.nd.SQ_l i w (Or.inl hwS)
  haveI := resFin D.nd i
  haveI := resChar D.nd i
  letI : TopologicalSpace (IsLocalRing.ResidueField (D.nd.O i)) := ⊥
  haveI : DiscreteTopology (IsLocalRing.ResidueField (D.nd.O i)) := ⟨rfl⟩
  haveI : CharP (IsLocalRing.ResidueField (D.nd.O i)) (D.nd.l i ^ 1) := by rw [pow_one]; infer_instance
  letI : Module (ZMod (D.nd.l i ^ 1)) (Fin D.R.r → IsLocalRing.ResidueField (D.nd.O i)) :=
    Module.compHom _ (ZMod.castHom (dvd_refl _) (IsLocalRing.ResidueField (D.nd.O i)))
  haveI : ContinuousConstSMul (ZMod (D.nd.l i ^ 1)) (Fin D.R.r → IsLocalRing.ResidueField (D.nd.O i)) :=
    ⟨fun _ => continuous_of_discreteTopology⟩
  let rho := (Formalism.MainNotions.N.twistRep (Formalism.MainNotions.N.glRep rb) (Formalism.MainNotions.SumRepresentations.At.chiEpsBar D.nd i e)).comp
    (Dec (F := D.host.E) (D.nd.plOm.1 w)).subtype
  let rhoZ : Representation (ZMod (D.nd.l i ^ 1)) ↥(Dec (F := D.host.E) (D.nd.plOm.1 w))
      (Fin D.R.r → IsLocalRing.ResidueField (D.nd.O i)) :=
    { toFun := fun g =>
        { toFun := rho g
          map_add' := map_add (rho g)
          map_smul' := fun c m => map_smul (rho g)
            (ZMod.castHom (dvd_refl _) (IsLocalRing.ResidueField (D.nd.O i)) c) m }
      map_one' := LinearMap.ext fun m => show rho 1 m = m by rw [map_one]; rfl
      map_mul' := fun g h => LinearMap.ext fun m => show rho (g * h) m = rho g (rho h m) by
        rw [map_mul]; rfl }
  have hrZ : ∀ g m, rhoZ g m = rho g m := fun _ _ => rfl

  have hU : IsOpen (((rb.ker ⊓ (Formalism.MainNotions.SumRepresentations.At.chiEpsBar D.nd i e).ker).comap
      (Dec (F := D.host.E) (D.nd.plOm.1 w)).subtype : Subgroup _) :
        Set ↥(Dec (F := D.host.E) (D.nd.plOm.1 w))) :=
    (hrb.1.inter (chiEpsBar_open D.nd i e)).preimage continuous_subtype_val
  have h1U : ∀ u ∈ ((rb.ker ⊓ (Formalism.MainNotions.SumRepresentations.At.chiEpsBar D.nd i e).ker).comap
      (Dec (F := D.host.E) (D.nd.plOm.1 w)).subtype), rhoZ u = 1 := by
    intro u hu
    have hu' := Subgroup.mem_inf.1 (Subgroup.mem_comap.1 hu)
    have ha : rb (u : G D.host.E D.nd.Om) = 1 := MonoidHom.mem_ker.1 hu'.1
    have hc : Formalism.MainNotions.SumRepresentations.At.chiEpsBar D.nd i e (u : G D.host.E D.nd.Om) = 1 := MonoidHom.mem_ker.1 hu'.2
    apply LinearMap.ext
    intro v
    show ((Formalism.MainNotions.SumRepresentations.At.chiEpsBar D.nd i e (u : G D.host.E D.nd.Om) :
        (IsLocalRing.ResidueField (D.nd.O i))ˣ) : IsLocalRing.ResidueField (D.nd.O i)) •
        Matrix.toLin' ((rb (u : G D.host.E D.nd.Om) : GL _ _) :
        Matrix (Fin D.R.r) (Fin D.R.r) (IsLocalRing.ResidueField (D.nd.O i))) v = v
    rw [ha, hc]
    simp
  have hcZ : ContAction rhoZ := contAction_of_open _ _ hU h1U

  have hγD : D.nd.gam0 i w ∈ Dec (F := D.host.E) (D.nd.plOm.1 w) := Ine_le_Dec _ (D.nd.locNd_chebotarevPlace_mem i w)
  have hc0 : IsLocalRing.residue (D.nd.O i) (chi1 D.nd i (D.nd.gam0 i w)) ≠ 0 :=
    ((Units.isUnit (D.nd.chi i 1 (D.nd.gam0 i w))).map (IsLocalRing.residue (D.nd.O i))).ne_zero
  have hbij : Function.Bijective (fun v : Fin D.R.r → IsLocalRing.ResidueField (D.nd.O i) =>
      rhoZ ⟨D.nd.gam0 i w, hγD⟩ v - v) := by
    have h2 : (fun v : Fin D.R.r → IsLocalRing.ResidueField (D.nd.O i) =>
        rhoZ ⟨D.nd.gam0 i w, hγD⟩ v - v) = fun v =>
        (IsLocalRing.residue (D.nd.O i) (chi1 D.nd i (D.nd.gam0 i w)))⁻¹ •
          Matrix.toLin' ((rb (D.nd.gam0 i w) : GL _ _) :
          Matrix (Fin D.R.r) (Fin D.R.r) (IsLocalRing.ResidueField (D.nd.O i))) v - v := by
      funext v
      show ((Formalism.MainNotions.SumRepresentations.At.chiEpsBar D.nd i e (D.nd.gam0 i w) : (IsLocalRing.ResidueField (D.nd.O i))ˣ) :
        IsLocalRing.ResidueField (D.nd.O i)) • Matrix.toLin' ((rb (D.nd.gam0 i w) : GL _ _) :
        Matrix (Fin D.R.r) (Fin D.R.r) (IsLocalRing.ResidueField (D.nd.O i))) v - v = _
      rw [Formalism.MainNotions.SumRepresentations.twisted_character_at_frobenius D.nd w hw e]
    rw [h2]
    exact twist_sub_bijective _ _ hc0 hnr
  have key := GlobalTheory.T.localCohomology_vanishes_tame_inertia_no_fixed hF hT hE D.host.E D.nd.Om (D.nd.l i)
    (Fin D.R.r → IsLocalRing.ResidueField (D.nd.O i)) (D.nd.plOm.1 w) w rhoZ (D.nd.plOm.2 w) hw hcZ
    ⟨⟨D.nd.gam0 i w, hγD⟩, D.nd.locNd_chebotarevPlace_mem i w, hbij⟩
  have hk := Formalism.MainNotions.N.CohomologyScalarsVanish.cohScalarsVanish (D.nd.l i ^ 1) (IsLocalRing.ResidueField (D.nd.O i))
    ↥(Dec (F := D.host.E) (D.nd.plOm.1 w)) (Fin D.R.r → IsLocalRing.ResidueField (D.nd.O i)) rho rhoZ hrZ key
  exact ⟨hk.2.1, hk.2.2⟩
end GlobalTheory.HOneTwoLevel
