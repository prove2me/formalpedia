-- Prove2me | solution 1 for HaarUnitaryL.stinespring_haar_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:59:59.672735+00:00
-- url     : https://prove2.me/submissions/4ed51af3-a7a4-4da5-9ce2-722256cc0d19

import Definitions.hex_b7.hex_8d.Def_Quantum_QuantumEntropy_HaarUnitaryMeasureCore
import Definitions.hex_a9.hex_ab.Def_Quantum_QuantumEntropy_HaarTwirl
import Theorems.hex_9e.hex_e3.Thm_HaarUnitaryL_twirlLeft_eq

set_option autoImplicit true
open QuantumState MeasureTheory TensorCFC
open HaarUnitaryCLM
open scoped TensorProduct
open HaarUnitaryL
universe u
variable {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂] [Nontrivial ℋ₁]
namespace HaarUnitaryL
theorem _root_.solution
    (U : unitary (L (ℋ₁ ⊗[ℂ] ℋ₂))) (τ : L ℋ₁) (γ : L ℋ₂) :
    TensorProduct.map ((Module.finrank ℂ ℋ₁ : ℂ)⁻¹ • (1 : L ℋ₁))
      (QuantumChannel.traceOutLeft
        ((U : L (ℋ₁ ⊗[ℂ] ℋ₂)) * TensorProduct.map τ γ * star (U : L (ℋ₁ ⊗[ℂ] ℋ₂)))) =
    twirlLeft
      ((U : L (ℋ₁ ⊗[ℂ] ℋ₂)) * TensorProduct.map τ γ * star (U : L (ℋ₁ ⊗[ℂ] ℋ₂))) :=
  (twirlLeft_eq _).symm
end HaarUnitaryL
