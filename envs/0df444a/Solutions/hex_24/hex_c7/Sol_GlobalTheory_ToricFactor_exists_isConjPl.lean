-- Prove2me | solution 1 for GlobalTheory.ToricFactor.exists_isConjPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:49:10.046643+00:00
-- url     : https://prove2.me/submissions/a3656c4d-1fa1-454c-8d75-6b1b4cf0703c

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_40.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissible
import Theorems.hex_ec.hex_18.Thm_GlobalTheory_ToricFactor_conj_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.ToricFactor
variable {R : Ranks} {H : Host R}
namespace GlobalTheory.ToricFactor
theorem _root_.solution (P : PlE H) : ∃ P', IsConjPl H P P' := by
  let c : 𝓞 H.E ≃+* 𝓞 H.E := RingOfIntegers.mapRingEquiv H.conj.toRingEquiv
  have hc : ∀ x, ((c x : 𝓞 H.E) : H.E) = H.conj (x : H.E) := fun x => rfl
  refine ⟨HeightOneSpectrum.comap (c : 𝓞 H.E →+* 𝓞 H.E) c.surjective P, fun x y hy => ?_⟩
  have : c y = x := RingOfIntegers.ext (by rw [hc, hy, conj_conj])
  show _ ↔ c y ∈ P.asIdeal
  rw [this]
end GlobalTheory.ToricFactor
