-- Prove2me | solution 1 for GlobalTheory.ImagDifferent.forall_trace_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:47:29.278254+00:00
-- url     : https://prove2.me/submissions/b894f2d7-ef1f-43f6-b636-b7be3711b3a1

import Mathlib
import Definitions.hex_4d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemInverseDifferentIdealPowRealIffUnramifiedCm
import Definitions.hex_9d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseDifferentLocalUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.ImagDifferent
namespace GlobalTheory.ImagDifferent
theorem _root_.solution {E : Type} [Field E] [NumberField E] (t : E) :
    (∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E (o * t))) ↔
      ∀ d ∈ differentIdeal ℤ (𝓞 E), IsIntegral ℤ ((d : E) * t) := by
  have hd : (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E)) =
      ((differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E))⁻¹ := by
    rw [coeIdeal_differentIdeal ℤ ℚ, inv_inv]
  have h1 : (∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E (o * t))) ↔
      t ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) := by
    rw [FractionalIdeal.mem_dual (one_ne_zero' (FractionalIdeal (𝓞 E)⁰ E))]
    constructor
    · intro h a ha
      obtain ⟨o, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 ha
      rw [Algebra.traceForm_apply, mul_comm]
      exact IsIntegrallyClosed.isIntegral_iff.1 (h o)
    · intro h o
      have := h o ((FractionalIdeal.mem_one_iff _).2 ⟨o, rfl⟩)
      rw [Algebra.traceForm_apply, mul_comm] at this
      exact IsIntegrallyClosed.isIntegral_iff.2 this
  rw [h1, hd, FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.2 differentIdeal_ne_bot)]
  constructor
  · intro h d hd
    obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1
      (h _ ((FractionalIdeal.mem_coeIdeal _).2 ⟨d, hd, rfl⟩))
    have hc' : (d : E) * t = (c : E) := by rw [mul_comm]; exact hc.symm
    rw [hc']
    exact c.2
  · intro h z hz
    obtain ⟨d, hd, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hz
    exact (FractionalIdeal.mem_one_iff _).2 ⟨⟨_, h d hd⟩, mul_comm _ _⟩
end GlobalTheory.ImagDifferent
