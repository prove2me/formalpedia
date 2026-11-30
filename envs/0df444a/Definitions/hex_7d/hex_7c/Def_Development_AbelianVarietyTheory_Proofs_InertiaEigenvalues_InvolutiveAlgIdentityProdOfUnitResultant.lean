-- Prove2me | Definitions.hex_7d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgIdentityProdOfUnitResultant
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgIdentityProdOfUnitResultant
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:20:25.602222+00:00
-- url     : https://prove2.me/theorems/7d7c761c-2fc0-5d52-99ae-b5e486b942e4
-- title:
--   Involutive Alg Identity Prod Of Unit Resultant
-- statement:
--   Definitions and structural lemmas for Involutive Alg Identity Prod Of Unit Resultant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvolutiveAlgIdentityProdOfUnitResultant.lean

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_6c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitLemmaSelfAdjointLieOfCountLimitDescent
import Definitions.hex_35.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GramDetEqNormMulGramDetOne
import Definitions.hex_47.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesOfSeparableCharPolyStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_91.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountProdOfIdempotentSeparableStatement
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_b8.Thm_GlobalTheory_LocFieldOfDVR_equivInt_val
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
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
attribute [local simp] GlobalTheory.LocFieldOfDVR.equivInt_val
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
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
namespace GlobalTheory.UnitLemma.ProdId
open GlobalTheory.UnitLemma Polynomial GlobalTheory.UnitLemma.Orbit
variable {K : UQ}
def onCl (B : InvAlg K) (F : B.A → ℚ) (hF : ∀ (x : B.A) (u : B.Aˣ), F (x * (u * B.σ (u : B.A))) = F x) :
    B.Cl → ℚ :=
  Quot.lift (fun x => F x.1) (by
    rintro x y ⟨u, hu⟩
    simp only [hu, hF])
def fixProd (B C : InvAlg K) : {x : (B.prod C).Aˣ // (B.prod C).σ (x : (B.prod C).A) = x} ≃
    {x : B.Aˣ // B.σ (x : B.A) = x} × {x : C.Aˣ // C.σ (x : C.A) = x} where
  toFun x := (⟨(MulEquiv.prodUnits (M := B.A) (N := C.A) x.1).1, congrArg Prod.fst x.2⟩,
    ⟨(MulEquiv.prodUnits (M := B.A) (N := C.A) x.1).2, congrArg Prod.snd x.2⟩)
  invFun y := ⟨(MulEquiv.prodUnits (M := B.A) (N := C.A)).symm (y.1.1, y.2.1), Prod.ext y.1.2 y.2.2⟩
  left_inv x := Subtype.ext (Units.ext rfl)
  right_inv y := Prod.ext (Subtype.ext (Units.ext rfl)) (Subtype.ext (Units.ext rfl))
def clProd (B C : InvAlg K) : (B.prod C).Cl ≃ B.Cl × C.Cl where
  toFun := Quot.lift (fun x => (Quot.mk _ (fixProd B C x).1, Quot.mk _ (fixProd B C x).2)) (by
    rintro x y ⟨u, hu⟩
    exact Prod.ext (Quot.sound ⟨(MulEquiv.prodUnits (M := B.A) (N := C.A) u).1, congrArg Prod.fst hu⟩)
      (Quot.sound ⟨(MulEquiv.prodUnits (M := B.A) (N := C.A) u).2, congrArg Prod.snd hu⟩))
  invFun k := Quot.lift₂ (fun x y => Quot.mk _ ((fixProd B C).symm (x, y)))
    (by
      rintro x y z ⟨u, hu⟩
      refine Quot.sound ⟨(MulEquiv.prodUnits (M := B.A) (N := C.A)).symm (1, u), Prod.ext ?_ hu⟩
      change (x.1 : B.A) = x.1 * (1 * B.σ 1)
      simp)
    (by
      rintro x y z ⟨u, hu⟩
      refine Quot.sound ⟨(MulEquiv.prodUnits (M := B.A) (N := C.A)).symm (u, 1), Prod.ext hu ?_⟩
      change (z.1 : C.A) = z.1 * (1 * C.σ 1)
      simp) k.1 k.2
  left_inv := by
    rintro ⟨x⟩
    exact congrArg (Quot.mk _) ((fixProd B C).left_inv x)
  right_inv := by
    rintro ⟨⟨x⟩, ⟨y⟩⟩
    rfl
def swap4 (B₁ B₂ C₁ C₂ : InvAlg K) :
    ((B₁.prod B₂).prod (C₁.prod C₂)).A ≃ₐ[K.E] ((B₁.prod C₁).prod (B₂.prod C₂)).A :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.prodProdProdComm B₁.A B₂.A C₁.A C₂.A) fun _ => rfl
end GlobalTheory.UnitLemma.ProdId


