-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.tw_g_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:31:41.651286+00:00
-- url     : https://prove2.me/submissions/b5ee925f-fd4b-49e3-8a4c-ef498eb2e52e

import Mathlib
import Definitions.hex_f4.hex_8c.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGDiff
import Definitions.hex_a9.hex_11.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGTheta
import Theorems.hex_f4.hex_c4.Thm_PositivityTheory_UnitarySelfGeneration_anti_ded
import Theorems.hex_fa.hex_af.Thm_PositivityTheory_UnitarySelfGeneration_bar_bar
import Theorems.hex_44.hex_71.Thm_PositivityTheory_UnitarySelfGeneration_tw_g_diff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (bar : 𝓞 E ≃+* 𝓞 E), (∀ a : 𝓞 E, ((bar a : 𝓞 E) : E) = IsCMField.complexConj E (a : E)) → Algebra.Unramified (𝓞 (maximalRealSubfield E)) (𝓞 E) → ∀ p : ℕ, p.Prime → ∃ θ : 𝓞 E, IsCoprime (θ - bar θ) (p : 𝓞 E) := by
  intro E _ _ _ bar hbar hunr p hp
  have hspan := PositivityTheory.UnitarySelfGeneration.tw_g_diff E bar hbar hunr
  have hinv : ∀ a, bar (bar a) = a := PositivityTheory.UnitarySelfGeneration.bar_bar bar hbar
  have hp0 : (p : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨x, -, hx⟩ := PositivityTheory.UnitarySelfGeneration.anti_ded bar hinv ⊤
    top_ne_bot (fun _ _ => Submodule.mem_top) hspan (p : 𝓞 E) hp0
  refine ⟨x, ?_⟩
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
  by_contra hne
  obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hne
  apply hx P hPmax (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  rw [Ideal.mul_top]
  exact hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
end PositivityTheory.UnitarySelfGeneration
