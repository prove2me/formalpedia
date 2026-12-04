-- Prove2me | Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
-- name    : GroundTheory_HeightsAndTheta_Theta_AdelicFourier
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T14:22:59.437719+00:00
-- url     : https://prove2.me/theorems/891810ef-3e05-5807-bf2e-9b14688b4a09
-- title:
--   Adelic Fourier
-- statement:
--   Definitions and structural lemmas for Adelic Fourier, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourier.lean

import Mathlib
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Theta
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix NumberField NumberField.mixedEmbedding
  IsDedekindDomain MeasureTheory Measure Matrix Module TensorProduct
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical nonZeroDivisors
noncomputable section
set_option synthInstance.maxSize 1000
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K]
variable {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable (K X) in

abbrev AdelicPoints : Type _ := 𝔸[K] ⊗[K] X
instance : TopologicalSpace (AdelicPoints K X) := moduleTopology 𝔸[K] (AdelicPoints K X)
instance : IsModuleTopology 𝔸[K] (AdelicPoints K X) := ⟨rfl⟩
instance : ContinuousAdd (AdelicPoints K X) := IsModuleTopology.toContinuousAdd 𝔸[K] _
instance : IsTopologicalAddGroup (AdelicPoints K X) := IsModuleTopology.topologicalAddGroup 𝔸[K] _
instance : MeasurableSpace (AdelicPoints K X) := borel _
instance : BorelSpace (AdelicPoints K X) := ⟨rfl⟩
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
def adelicCoord (b : Basis ι K X) : AdelicPoints K X ≃ₗ[𝔸[K]] (ι → 𝔸[K]) :=
  (b.baseChange 𝔸[K]).equivFun
def adelicCoordHomeomorph (b : Basis ι K X) : AdelicPoints K X ≃ₜ (ι → 𝔸[K]) where
  toEquiv := (adelicCoord b).toEquiv
  continuous_toFun := IsModuleTopology.continuous_of_linearMap (adelicCoord b).toLinearMap
  continuous_invFun := IsModuleTopology.continuous_of_linearMap (adelicCoord b).symm.toLinearMap
variable (K X) in

def adelicPointsMeasure : Measure (AdelicPoints K X) :=
  (adeleMeasurePi K (ι := Fin (finrank K X))).map (adelicCoord (Module.finBasis K X)).symm
instance : (adelicPointsMeasure K X).IsAddHaarMeasure :=
  isAddHaarMeasure_map _ (adelicCoord (Module.finBasis K X)).symm.toLinearMap.toAddMonoidHom
    (adelicCoordHomeomorph (Module.finBasis K X)).symm.continuous
    (adelicCoord (Module.finBasis K X)).symm.surjective
    (adelicCoordHomeomorph (Module.finBasis K X)).symm.isClosedEmbedding.tendsto_cocompact
variable (K X) in

def schwartzBruhatPoints : Submodule ℂ (AdelicPoints K X → ℂ) :=
  (schwartzBruhatPi K (Fin (finrank K X))).comap
    (LinearMap.funLeft ℂ ℂ (adelicCoord (Module.finBasis K X)).symm)
variable (B : LinearMap.BilinForm K X)
abbrev adelicForm : LinearMap.BilinForm 𝔸[K] (AdelicPoints K X) := B.baseChange 𝔸[K]
def pointsFourier (f : AdelicPoints K X → ℂ) (y : AdelicPoints K X) : ℂ :=
  ∫ x, f x * (adelicChar K (adelicForm B x y) : ℂ) ∂adelicPointsMeasure K X
def rationalAdelicPoint : X →ₗ[K] AdelicPoints K X := TensorProduct.mk K 𝔸[K] X 1
variable (K) in

def lineForm : LinearMap.BilinForm K K := LinearMap.mul K K
variable (K ι) in

def gaussianInfPi : 𝓢(ι → mixedSpace K, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEuclidPi K (ι := ι)) (gaussianSchwartz (EuclidPi K ι))
variable (K) in

def gaussianLattice : AdelicPoints K K → ℂ :=
  schwartzBruhatTensorPi (gaussianInfPi K (Fin (finrank K K)))
      (finiteTensor fun _ ↦ cosetIndicator (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) 0) ∘
    adelicCoord (Module.finBasis K K)
end
end GroundTheory.Heights₂.Theta


