-- Prove2me | solution 1 for UpperTheory.V.K.shaDualCard
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:55:54.810688+00:00
-- url     : https://prove2.me/submissions/74edd41f-b1d6-4cf4-ad06-1faacb47d361

import Definitions.hex_0a.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_Bridge
import Definitions.hex_07.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LengthEqLengthInvariantsOfTorsionLevels
import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_24.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_ShaDualCard
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CycInertial.coe_gen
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology GlobalTheory.TateLimit UpperTheory.V UpperTheory.V.Kum UpperTheory.V.K
private theorem mapH1_mem_sha {R G M M' I : Type} {Dd : I → Type} [CommRing R] [Group G] [TopologicalSpace G]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M]
    [AddCommGroup M'] [Module R M'] [TopologicalSpace M'] [IsTopologicalAddGroup M'] [ContinuousConstSMul R M']
    [∀ i, Group (Dd i)] [∀ i, TopologicalSpace (Dd i)] (φ : ∀ i, Dd i →* G) (hφ : ∀ i, Continuous (φ i))
    (ρ : Representation R G M) (ρ' : Representation R G M') (u : M →ₗ[R] M') (hu : Continuous u)
    (he : ∀ g m, u (ρ g m) = ρ' g (u m)) (x : H1 ρ) (hx : x ∈ Sha1 ρ φ hφ) :
    mapH1 ρ ρ' u hu he x ∈ Sha1 ρ' φ hφ := by
  simp only [Sha1, Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
  intro i
  have key : resH1 ρ' (φ i) (hφ i) (mapH1 ρ ρ' u hu he x) =
      mapH1 (ρ.comp (φ i)) (ρ'.comp (φ i)) u hu (fun g m => he _ m) (resH1 ρ (φ i) (hφ i) x) := by
    induction x using Submodule.Quotient.induction_on with
    | H z => rfl
  rw [key, hx i, map_zero]
private theorem mapH1_comp {R G M M' : Type} [CommRing R] [Group G] [TopologicalSpace G]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M]
    [AddCommGroup M'] [Module R M'] [TopologicalSpace M'] [IsTopologicalAddGroup M'] [ContinuousConstSMul R M']
    (ρ : Representation R G M) (ρ' : Representation R G M') (u : M →ₗ[R] M') (hu : Continuous u)
    (he : ∀ g m, u (ρ g m) = ρ' g (u m)) (w : M' →ₗ[R] M) (hw : Continuous w)
    (he' : ∀ g m, w (ρ' g m) = ρ g (w m)) (h : ∀ m, w (u m) = m) (x : H1 ρ) :
    mapH1 ρ' ρ w hw he' (mapH1 ρ ρ' u hu he x) = x := by
  induction x using Submodule.Quotient.induction_on with
  | H z => exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun g => h _))
private theorem card_sha_congr {R G M M' I : Type} {Dd : I → Type} [CommRing R] [Group G] [TopologicalSpace G]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M]
    [AddCommGroup M'] [Module R M'] [TopologicalSpace M'] [IsTopologicalAddGroup M'] [ContinuousConstSMul R M']
    [∀ i, Group (Dd i)] [∀ i, TopologicalSpace (Dd i)] (φ : ∀ i, Dd i →* G) (hφ : ∀ i, Continuous (φ i))
    (ρ : Representation R G M) (ρ' : Representation R G M') (u : M ≃ₗ[R] M') (hu : Continuous u)
    (hw : Continuous u.symm) (he : ∀ g m, u (ρ g m) = ρ' g (u m)) :
    Nat.card (Sha1 ρ φ hφ) = Nat.card (Sha1 ρ' φ hφ) := by
  have he' : ∀ g m, u.symm (ρ' g m) = ρ g (u.symm m) := fun g m => by
    rw [LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply]
  exact Nat.card_congr
    { toFun := fun x => ⟨_, mapH1_mem_sha φ hφ ρ ρ' u.toLinearMap hu he x.1 x.2⟩
      invFun := fun x => ⟨_, mapH1_mem_sha φ hφ ρ' ρ u.symm.toLinearMap hw he' x.1 x.2⟩
      left_inv := fun x => Subtype.ext (mapH1_comp ρ ρ' u.toLinearMap hu he u.symm.toLinearMap hw he'
        u.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (mapH1_comp ρ' ρ u.symm.toLinearMap hw he' u.toLinearMap hu he
        u.apply_symm_apply x.1) }
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology GlobalTheory.TateLimit UpperTheory.V UpperTheory.V.Kum UpperTheory.V.K
namespace UpperTheory.V.K
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (L Ω : Type) [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] (D : LData L Ω l) (n : ℤ), (∀ g, redChar D.chi 1 g = 1) → Nat.card (Sha1 (zd D n 1) (locFam D.S D.A) (continuous_locFam D.S D.A)) = Nat.card (ShaZm D 1 0) := by
  intro l _ L Ω _ _ _ _ _ D n h
  let ev : TDual (ZMod (l ^ 1)) (ZMod (l ^ 1)) →ₗ[ZMod (l ^ 1)] ZMod (l ^ 1) :=
    { toFun := fun φ => φ 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hlin : ∀ (φ : TDual (ZMod (l ^ 1)) (ZMod (l ^ 1))) (m : ZMod (l ^ 1)), φ m = m * φ 1 :=
    fun φ m => by
      have := LinearMap.map_smul (show ZMod (l ^ 1) →ₗ[ZMod (l ^ 1)] ZMod (l ^ 1) from φ) m 1
      rw [smul_eq_mul, mul_one, smul_eq_mul] at this
      exact this
  have hev : Function.Bijective ev := by
    refine ⟨fun φ ψ h => TDual.ext fun m => ?_, fun y => ⟨y • TDual.mk LinearMap.id, ?_⟩⟩
    · rw [hlin φ, hlin ψ]; exact congrArg _ h
    · exact mul_one y
  have hn : ∀ g, redChar (D.chi ^ n) 1 g = 1 := fun g => by
    have : redChar (D.chi ^ n) 1 g = redChar D.chi 1 g ^ n := by
      simp only [redChar, MonoidHom.comp_apply, MonoidHom.zpow_apply, map_zpow]
    rw [this, h, one_zpow]
  refine card_sha_congr _ _ _ (zmTw D 1 0) (LinearEquiv.ofBijective ev hev) continuous_of_discreteTopology
    continuous_of_discreteTopology fun g m => ?_
  have h0 : ∀ x, zmTw D 1 0 g x = x := fun x => by simp [zmTw]
  rw [h0]
  change ((redChar D.chi 1 g : (ZMod (l ^ 1))ˣ) : ZMod (l ^ 1)) *
    m (((redChar (D.chi ^ n) 1 g⁻¹ : (ZMod (l ^ 1))ˣ) : ZMod (l ^ 1)) * 1) = m 1
  rw [h, hn, Units.val_one, one_mul, one_mul]
end UpperTheory.V.K
