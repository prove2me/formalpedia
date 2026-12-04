-- Prove2me | Definitions.hex_70.hex_06.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_StdFormOneNondegenerate
-- name    : GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_StdFormOneNondegenerate
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T16:20:02.597428+00:00
-- url     : https://prove2.me/theorems/7006f2cd-67ba-5426-8c02-9008b73bb56f
-- title:
--   Std Form One Nondegenerate
-- statement:
--   Definitions and structural lemmas for Std Form One Nondegenerate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/WeilPolarization/StdFormOneNondegenerate.lean

import Mathlib
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Definitions.hex_f5.hex_37.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_WmSysObjects
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Heights₂.Theta
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix NumberField IsDedekindDomain Matrix
open scoped NumberField.AdeleRing ComplexOrder nonZeroDivisors
noncomputable section
set_option linter.unusedSectionVars false
section Objects
variable {K : Type*} [Field K] [NumberField K]
variable {X : Type*} [AddCommGroup X] [Module K X]
def rationalTheta [FiniteDimensional K X] (Φ : AdelicPoints K X → ℂ) : ℂ :=
  ∑' ξ : X, Φ (rationalAdelicPoint ξ)
end Objects
def ThetaAbsConv.Statement : Prop :=
  ∀ (K W X Y : Type) [Field K] [NumberField K] [AddCommGroup W] [Module K W]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X] [AddCommGroup Y] [Module K Y]
    (ω : LinearMap.BilinForm K W), ω.IsAlt → ω.Nondegenerate →
    ∀ (_ : SympPolarization ω X Y) (Φ : AdelicPoints K X → ℂ), Φ ∈ schwartzBruhatPoints K X →
      Summable (fun ξ : X ↦ ‖Φ (rationalAdelicPoint ξ)‖)
def ThetaNeZero.Statement : Prop :=
  ∀ (K W X Y : Type) [Field K] [NumberField K] [AddCommGroup W] [Module K W]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X] [AddCommGroup Y] [Module K Y]
    (ω : LinearMap.BilinForm K W), ω.IsAlt → ω.Nondegenerate →
    ∀ (_ : SympPolarization ω X Y),
      ∃ Φ : AdelicPoints K X → ℂ, Φ ∈ schwartzBruhatPoints K X ∧ rationalTheta Φ ≠ 0
section Inhabitants
variable (K : Type*) [Field K] [NumberField K]
variable (X : Type*) [AddCommGroup X] [Module K X] [FiniteDimensional K X]
def latticeGaussian : AdelicPoints K X → ℂ :=
  schwartzBruhatTensorPi (gaussianInfPi K (Fin (Module.finrank K X)))
      (finiteTensor fun _ ↦ cosetIndicator (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) 0) ∘
    adelicCoord (Module.finBasis K X)
end Inhabitants
end
end GroundTheory.Heights₂.Theta


