-- Prove2me | solution 1 for GlobalTheory.CMVal.HatPlace.exists_integer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:54:49.038571+00:00
-- url     : https://prove2.me/submissions/88051678-09a6-4ab3-a960-ee5e28b14bd1

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_ab.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderOfLocalCongruenceSplit
import Definitions.hex_7b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderIffPlacewise
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.Euler
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.HatPlace
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CMVal.HatPlace
theorem _root_.solution {f : E} (hf : f ∈ maximalRealSubfield E)
    (h : ∀ w, Valued.v (algebraMap E (Af E) f w) ≤ 1) : ∃ a : OF E, algebraMap (OF E) E a = f := by
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 E) E f fun w => by
    have := h w
    rwa [FiniteAdeleRing.algebraMap_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at this
  have h1 : IsIntegral ℤ f := hb ▸ b.isIntegral_coe
  have h2 : IsIntegral ℤ (⟨f, hf⟩ : maximalRealSubfield E) :=
    (isIntegral_algebraMap_iff (A := maximalRealSubfield E) (B := E) (RingHom.injective _)).1 h1
  exact ⟨⟨_, h2⟩, rfl⟩
end GlobalTheory.CMVal.HatPlace
