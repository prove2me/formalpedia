-- Prove2me | solution 1 for GlobalTheory.LKTrip.LevelExists.isOpen_isCompact_tensorIntAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:20:33.83358+00:00
-- url     : https://prove2.me/submissions/18db4c7b-f169-4874-91a4-687aeae77c7e

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
open GlobalTheory.LKTrip.LevelExists
variable (R : Type) [CommRing R] [Algebra ℚ R] [TopologicalSpace R] [IsTopologicalRing R]
  (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.LKTrip.LevelExists
theorem _root_.solution (A : Type) [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] (O : Subring R)
    (hOo : IsOpen (O : Set R)) (hOc : IsCompact (O : Set R)) :
    @IsOpen _ (moduleTopology R (R ⊗[ℚ] A)) (tensorIntAlg R A O : Set (R ⊗[ℚ] A)) ∧
      @IsCompact _ (moduleTopology R (R ⊗[ℚ] A)) (tensorIntAlg R A O : Set (R ⊗[ℚ] A)) := by
  letI : TopologicalSpace (R ⊗[ℚ] A) := moduleTopology R (R ⊗[ℚ] A)
  haveI : IsModuleTopology R (R ⊗[ℚ] A) := ⟨rfl⟩
  haveI : IsTopologicalRing (R ⊗[ℚ] A) := IsModuleTopology.isTopologicalRing R (R ⊗[ℚ] A)
  set bS := Algebra.TensorProduct.basis R (Module.finBasis ℚ A) with hbS
  set L := mulMatAlg R A with hL
  have hLc : Continuous L := IsModuleTopology.continuous_of_linearMap L.toLinearMap
  set box : Set (Matrix (Fin (Module.finrank ℚ A)) (Fin (Module.finrank ℚ A)) R) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ (O : Set R) with hbox
  have hset : (tensorIntAlg R A O : Set (R ⊗[ℚ] A)) = L ⁻¹' box := by
    ext x
    constructor
    · intro h i _ j _; exact h i j
    · intro h i j; exact h i trivial j trivial
  have hopen : IsOpen (tensorIntAlg R A O : Set (R ⊗[ℚ] A)) := by
    rw [hset]
    exact hLc.isOpen_preimage _ (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_set_pi Set.finite_univ fun _ _ ↦ hOo)
  refine ⟨hopen, ?_⟩
  have hboxc : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ hOc
  set w := bS.equivFun 1
  let ψ : Matrix (Fin (Module.finrank ℚ A)) (Fin (Module.finrank ℚ A)) R → R ⊗[ℚ] A :=
    fun M ↦ bS.equivFun.symm (M *ᵥ w)
  have hψ : Continuous ψ :=
    (IsModuleTopology.continuous_of_linearMap bS.equivFun.symm.toLinearMap).comp
      (continuous_id.matrix_mulVec continuous_const)
  have e : ∀ f : Module.End R (R ⊗[ℚ] A), LinearMap.toMatrixAlgEquiv bS f = LinearMap.toMatrix bS bS f :=
    fun f ↦ by ext i j; simp [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
  have hrec : ∀ x, ψ (L x) = x := by
    intro x
    show bS.equivFun.symm (LinearMap.toMatrixAlgEquiv bS (Algebra.lmul R (R ⊗[ℚ] A) x) *ᵥ bS.equivFun 1) = x
    rw [e, Module.Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr, ← Module.Basis.equivFun_apply,
      LinearEquiv.symm_apply_apply]
    simp
  have hsub : (tensorIntAlg R A O : Set (R ⊗[ℚ] A)) ⊆ ψ '' box := by
    intro x hx
    refine ⟨L x, by rw [hset] at hx; exact hx, hrec x⟩
  have hcl : IsClosed (tensorIntAlg R A O : Set (R ⊗[ℚ] A)) :=
    AddSubgroup.isClosed_of_isOpen (tensorIntAlg R A O).toAddSubgroup hopen
  exact (hboxc.image hψ).of_isClosed_subset hcl hsub
end GlobalTheory.LKTrip.LevelExists
