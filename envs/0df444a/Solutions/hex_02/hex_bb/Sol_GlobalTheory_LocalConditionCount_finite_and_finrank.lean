-- Prove2me | solution 1 for GlobalTheory.LocalConditionCount.finite_and_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:31:00.494938+00:00
-- url     : https://prove2.me/submissions/f99ab1b1-7ce4-4b3e-9a19-36e4dd6d3f6c

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_ea.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteContinuousCocyclesLocalGaloisRep
import Definitions.hex_04.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCastPowNeZero
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalGaloisRepInvariantsFromFractionRing
import Definitions.hex_4f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankDdRFinsum
import Definitions.hex_a4.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationLtOneIff
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
import Definitions.hex_82.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisEmbeddingCount
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Definitions.hex_e5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralNormLe
import Definitions.hex_ac.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCountOfSetup
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.LocalConditionCount
namespace GlobalTheory.LocalConditionCount
theorem _root_.solution {O L G H ι : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O] [Field L] [Algebra O L]
    [IsFractionRing O L] (e : G ≃ H) (W : Submodule L (H → ι → L)) [FiniteDimensional L W]
    (Z : Submodule O (G → ι → O)) (hZ : ∀ y, y ∈ Z ↔ (fun h a => algebraMap O L (y (e.symm h) a)) ∈ W)
    (hW : ∀ w ∈ W, ∃ d : O, d ≠ 0 ∧ ∃ f : H → ι → O, ∀ h a, algebraMap O L (f h a) = algebraMap O L d * w h a) :
    Module.Finite O Z ∧ Module.finrank O Z = Module.finrank L W := by
  classical
  have hinj := IsFractionRing.injective O L
  let φ : Z →ₗ[O] W :=
    { toFun := fun y => ⟨_, (hZ y).1 y.2⟩
      map_add' := fun a b => Subtype.ext (by funext g j; simp)
      map_smul' := fun c a => Subtype.ext (by funext g j; simp [Algebra.smul_def]) }
  have hφ : ∀ (y : Z) h a, (φ y).1 h a = algebraMap O L (y.1 (e.symm h) a) := fun _ _ _ => rfl
  have hφi : Function.Injective φ := fun y y' h => Subtype.ext (funext fun g => funext fun a => hinj (by
    have := congrFun (congrFun (congrArg Subtype.val h) (e g)) a
    rwa [hφ, hφ, e.symm_apply_apply] at this))
  constructor
  · let F : Finset (H × ι) → Submodule L W := fun s =>
      { carrier := {w | ∀ p ∈ s, w.1 p.1 p.2 = 0}
        zero_mem' := fun _ _ => rfl
        add_mem' := fun {a b} ha hb p hp => by simp [ha p hp, hb p hp]
        smul_mem' := fun c a ha p hp => by simp [ha p hp] }
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (wellFounded_lt (α := Submodule L W)).has_min (Set.range F) ⟨_, ∅, rfl⟩
    have h0 : ∀ w ∈ F s, w = 0 := fun w hw => Subtype.ext (funext fun h => funext fun a => by
      have h1 : F (insert (h, a) s) ≤ F s := fun w hw p hp => hw p (Finset.mem_insert_of_mem hp)
      have h2 := h1.eq_of_not_lt (hs _ ⟨_, rfl⟩)
      exact (h2.ge hw) (h, a) (Finset.mem_insert_self _ _))
    let ev : Z →ₗ[O] (s → O) :=
      { toFun := fun y p => y.1 (e.symm p.1.1) p.1.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine Module.Finite.of_injective ev ((injective_iff_map_eq_zero _).2 fun y hy => hφi ?_)
    rw [map_zero]
    refine h0 _ fun p hp => ?_
    have : y.1 (e.symm p.1) p.2 = 0 := congrFun hy ⟨p, hp⟩
    rw [hφ, this, map_zero]
  · haveI : IsLocalizedModule (nonZeroDivisors O) φ := by
      refine ⟨fun s => ?_, fun y => ?_, fun {x y} h => ⟨1, by rw [hφi h]⟩⟩
      · have hs : algebraMap O L s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
        rw [Module.End.isUnit_iff]
        refine ⟨fun a b h => ?_, fun a => ⟨(algebraMap O L s)⁻¹ • a, ?_⟩⟩
        · simp only [Module.algebraMap_end_apply] at h
          rw [← algebraMap_smul L, ← algebraMap_smul L (s : O) b] at h
          exact smul_right_injective _ hs h
        · rw [Module.algebraMap_end_apply, ← algebraMap_smul L, smul_inv_smul₀ hs]
      · obtain ⟨d, hd, f, hf⟩ := hW y.1 y.2
        have e0 : (fun h a => algebraMap O L (f (e (e.symm h)) a)) = algebraMap O L d • y.1 := by
          funext h a
          rw [e.apply_symm_apply, hf]
          rfl
        refine ⟨(⟨fun g => f (e g), (hZ _).2 (e0 ▸ W.smul_mem _ y.2)⟩, ⟨d, mem_nonZeroDivisors_of_ne_zero hd⟩), ?_⟩
        refine Subtype.ext (Eq.trans ?_ e0.symm)
        exact (algebraMap_smul L d y.1).symm
    rw [← IsLocalizedModule.finrank_eq (nonZeroDivisors O) φ le_rfl, Module.finrank, Module.finrank,
      IsLocalization.rank_eq L (nonZeroDivisors O) le_rfl]
end GlobalTheory.LocalConditionCount
