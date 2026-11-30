-- Prove2me | Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivationDivisibleOfCocomm
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivationDivisibleOfCocomm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:54:41.259396+00:00
-- url     : https://prove2.me/theorems/af8b9e81-87e0-4f07-b24b-1e5bbe1b8917
-- title:
--   Derivation Divisible Of Cocomm
-- statement:
--   Definitions and structural lemmas for Derivation Divisible Of Cocomm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DerivationDivisibleOfCocomm.lean

import Mathlib
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_IsOpenPart
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_6f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralOfDivisibleCharactersStatement
import Definitions.hex_83.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSmulLeOneOfPrimitiveBoundedPowersStatement
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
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
open Formalism.MainNotions.DIV.Cons (intO)
open TensorProduct Coalgebra WithConv
namespace GlobalTheory.GroupLikeDerivation
section Norm
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
  {M : Type} [AddCommGroup M] [Module ↥(intO C) M]
def supNorm (f : WithConv (M →ₗ[↥(intO C)] C)) : ℝ := ⨆ m, ‖f.ofConv m‖
end Norm
section Conv
variable {R C A : Type} [CommRing R] [CommRing C] [Algebra R C] [CommRing A] [Bialgebra R A]
def extProd (f g : WithConv (A →ₗ[R] C)) : WithConv (A ⊗[R] A →ₗ[R] C) :=
  toConv ((Algebra.TensorProduct.lmul' R (S := C)).toLinearMap ∘ₗ TensorProduct.map f.ofConv g.ofConv)
@[simp] theorem extProd_tmul (f g : WithConv (A →ₗ[R] C)) (a b : A) :
    (extProd f g).ofConv (a ⊗ₜ b) = f.ofConv a * g.ofConv b := by
  simp [extProd]
theorem extProd_mul (f g h k : WithConv (A →ₗ[R] C)) :
    extProd f g * extProd h k = extProd (f * h) (g * k) := by
  have h1 := TensorProduct.map_convMul_map (f := f) (h := h) (g := g) (k := k)
  have h2 := LinearMap.algHom_comp_convMul_distrib (Algebra.TensorProduct.lmul' R (S := C))
    (toConv (TensorProduct.map f.ofConv g.ofConv)) (toConv (TensorProduct.map h.ofConv k.ofConv))
  rw [h1] at h2
  exact (congrArg toConv h2).symm
theorem tensor_ext {f g : WithConv (A ⊗[R] A →ₗ[R] C)}
    (h : ∀ a b, f.ofConv (a ⊗ₜ b) = g.ofConv (a ⊗ₜ b)) : f = g :=
  WithConv.ext (TensorProduct.ext' h)
theorem extProd_one : extProd (1 : WithConv (A →ₗ[R] C)) 1 = 1 :=
  tensor_ext fun a b => by simp [mul_comm]
variable (R C A) in

def inlHom : WithConv (A →ₗ[R] C) →ₐ[C] WithConv (A ⊗[R] A →ₗ[R] C) :=
  AlgHom.ofLinearMap
    { toFun := fun f => extProd f 1
      map_add' := fun f g => tensor_ext fun a b => by simp [add_mul]
      map_smul' := fun c f => tensor_ext fun a b => by simp [mul_assoc] }
    extProd_one fun f g => by simp [extProd_mul]
variable (R C A) in

def inrHom : WithConv (A →ₗ[R] C) →ₐ[C] WithConv (A ⊗[R] A →ₗ[R] C) :=
  AlgHom.ofLinearMap
    { toFun := fun f => extProd 1 f
      map_add' := fun f g => tensor_ext fun a b => by simp [mul_add]
      map_smul' := fun c f => tensor_ext fun a b => by simp [mul_left_comm] }
    extProd_one fun f g => by simp [extProd_mul]
variable (R C A) in

def mulHom : WithConv (A →ₗ[R] C) →ₐ[C] WithConv (A ⊗[R] A →ₗ[R] C) :=
  AlgHom.ofLinearMap
    { toFun := fun f => toConv (f.ofConv ∘ₗ (Bialgebra.mulCoalgHom R A).toLinearMap)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
    (tensor_ext fun a b => by simp [mul_comm])
    fun f g => congrArg toConv (LinearMap.convMul_comp_coalgHom_distrib f g _)
variable (R C A) in

def extendHom : WithConv (A →ₗ[R] R) →ₐ[R] WithConv (A →ₗ[R] C) :=
  AlgHom.ofLinearMap
    { toFun := fun f => toConv ((Algebra.ofId R C).toLinearMap ∘ₗ f.ofConv)
      map_add' := fun f g => WithConv.ext (LinearMap.ext fun a => by simp)
      map_smul' := fun c f => WithConv.ext (LinearMap.ext fun a =>
        map_smul (Algebra.ofId R C).toLinearMap c (f.ofConv a)) }
    (WithConv.ext (LinearMap.ext fun a => by simp))
    fun f g => congrArg toConv (LinearMap.algHom_comp_convMul_distrib _ f g)
end Conv
end GlobalTheory.GroupLikeDerivation


