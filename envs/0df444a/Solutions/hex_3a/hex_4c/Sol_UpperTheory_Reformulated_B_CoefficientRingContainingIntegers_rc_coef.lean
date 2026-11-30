-- Prove2me | solution 1 for UpperTheory.Reformulated.B.CoefficientRingContainingIntegers.rc_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:35:20.414898+00:00
-- url     : https://prove2.me/submissions/05608a42-1001-4687-82b5-b2f02991fa9d

import Mathlib
import Definitions.hex_de.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_DirichletPrimeToLPartMulLPowerPart
import Definitions.hex_22.hex_6b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsIntegralOfNormLeOne
import Definitions.hex_e9.hex_39.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DvrOfNormIntegral
import Definitions.hex_73.hex_d5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ReducedCoefficients
import Theorems.hex_e8.hex_77.Thm_UpperTheory_dvr_of_norm_integral
import Theorems.hex_9b.hex_94.Thm_UpperTheory_padicAlgCl_isIntegral_of_norm_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Reformulated UpperTheory.Reformulated.B UpperTheory.Reformulated.B.CoefficientRingContainingIntegers
namespace UpperTheory.Reformulated.B.CoefficientRingContainingIntegers
theorem _root_.solution {l : ℕ} [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K] :
    ∃ c : UpperTheory.V.HV.Coef l, ∀ x ∈ K, ‖x‖ ≤ 1 → x ∈ c.O := by
  have hD : IsDiscreteValuationRing (integralClosure ℤ_[l] K) := UpperTheory.dvr_of_norm_integral K (fun x hx => UpperTheory.padicAlgCl_isIntegral_of_norm_le_one x hx)
  have hF : Module.Finite ℤ_[l] (integralClosure ℤ_[l] K) :=
    IsIntegralClosure.finite ℤ_[l] ℚ_[l] K (integralClosure ℤ_[l] K)
  let f : K →ₐ[ℤ_[l]] PadicAlgCl l := K.val.restrictScalars ℤ_[l]
  have hf : Function.Injective f := Subtype.val_injective
  let e := (integralClosure ℤ_[l] K).equivMapOfInjective f hf
  refine ⟨⟨(integralClosure ℤ_[l] K).map f,
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e,
    Module.Finite.equiv e.toLinearEquiv⟩, fun x hx h1 => ?_⟩
  exact ⟨⟨x, hx⟩, (isIntegral_algHom_iff f hf).1 (UpperTheory.padicAlgCl_isIntegral_of_norm_le_one x h1), rfl⟩
end UpperTheory.Reformulated.B.CoefficientRingContainingIntegers
