-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitNorm.isUnit_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:19:02.569617+00:00
-- url     : https://prove2.me/submissions/826c936d-7003-4cff-b0b0-bbd7a6a57658

import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_b6.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapIntegralProperty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitNorm
open PositivityTheory.Rg.Tf.Loc
noncomputable section
variable {O : Type} [CommRing O]
namespace GlobalTheory.CompanionTheory.UnitNorm
theorem _root_.solution (P : O[X]) (h0 : IsUnit (P.coeff 0)) : IsUnit (AdjoinRoot.root P) := by
  obtain ⟨u, hu⟩ := h0
  have h1 : AdjoinRoot.mk P (P.divX * X + C (P.coeff 0)) = 0 := by
    rw [Polynomial.divX_mul_X_add]; exact AdjoinRoot.mk_self
  rw [map_add, map_mul, ← hu] at h1
  have h2 : AdjoinRoot.root P * (-(AdjoinRoot.of P (u⁻¹ : Oˣ).val * AdjoinRoot.mk P P.divX)) = 1 := by
    have h3 : AdjoinRoot.mk P (C (u : O)) * AdjoinRoot.of P (u⁻¹ : Oˣ).val = 1 := by
      show AdjoinRoot.of P (u : O) * AdjoinRoot.of P (u⁻¹ : Oˣ).val = 1
      rw [← map_mul, Units.mul_inv, map_one]
    have h4 : AdjoinRoot.mk P X = AdjoinRoot.root P := rfl
    rw [h4] at h1
    calc AdjoinRoot.root P * (-(AdjoinRoot.of P (u⁻¹ : Oˣ).val * AdjoinRoot.mk P P.divX))
        = -((AdjoinRoot.mk P P.divX * AdjoinRoot.root P) * AdjoinRoot.of P (u⁻¹ : Oˣ).val) := by ring
      _ = -((-(AdjoinRoot.mk P (C (u : O)))) * AdjoinRoot.of P (u⁻¹ : Oˣ).val) := by
          rw [eq_neg_of_add_eq_zero_left h1]
      _ = 1 := by rw [neg_mul, neg_neg, h3]
  exact IsUnit.of_mul_eq_one _ h2
end GlobalTheory.CompanionTheory.UnitNorm
