-- Prove2me | solution 1 for GlobalTheory.InertConjVal.intVal_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:49:49.997706+00:00
-- url     : https://prove2.me/submissions/73cbf43d-39a9-4186-82e8-81a4f5559129

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationAlgHomEqOfInertPrime
import Theorems.hex_75.hex_09.Thm_GlobalTheory_InertConjVal_coe_phiO
import Theorems.hex_e9.hex_13.Thm_GlobalTheory_InertConjVal_intVal_phi_le
import Theorems.hex_f1.hex_0a.Thm_GlobalTheory_InertConjVal_bij

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertConjVal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.InertConjVal
theorem _root_.solution (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    (hin : Formalism.UG.IsInertAt F E v w) (y : 𝓞 E) :
    w.intValuation (phiO σ y) = w.intValuation y := by
  refine le_antisymm (intVal_phi_le σ v w hin y) ?_
  let τ : E ≃ₐ[F] E := AlgEquiv.ofBijective σ (bij σ)
  have h := intVal_phi_le (τ.symm : E →ₐ[F] E) v w hin (phiO σ y)
  have e : phiO (τ.symm : E →ₐ[F] E) (phiO σ y) = y := by
    apply RingOfIntegers.ext
    rw [coe_phiO, coe_phiO]
    show τ.symm (τ (y : E)) = (y : E)
    exact τ.symm_apply_apply _
  rwa [e] at h
end GlobalTheory.InertConjVal
