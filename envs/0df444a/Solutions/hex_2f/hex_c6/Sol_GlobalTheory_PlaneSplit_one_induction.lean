-- Prove2me | solution 1 for GlobalTheory.PlaneSplit.one_induction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:18:21.026059+00:00
-- url     : https://prove2.me/submissions/73412f77-b8f0-4aaf-a249-9e6e34526213

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_71.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnimodularPlaneSplitAlongVector
import Theorems.hex_53.hex_10.Thm_GlobalTheory_PlaneSplit_int_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.PlaneSplit
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace GlobalTheory.PlaneSplit
theorem _root_.solution (P N : Submodule (𝓞 E) E) (β : E) (hβ : star β = β) (hβ0 : β ≠ 0) (hfg : P.FG)
    (hne : P ≠ ⊥) (hN : ∀ t, t ∈ N ↔ ∀ a ∈ P, IsIntegral ℤ (star a * β * t)) (Q : E → Prop)
    (hadd : ∀ a b, Q a → Q b → Q (a + b)) (hQ : ∀ x ∈ N, ∀ a ∈ P, Q (star x * β * a)) : Q 1 := by
  let I : FractionalIdeal (nonZeroDivisors (𝓞 E)) E := ⟨P, FractionalIdeal.isFractional_of_fg hfg⟩
  have hI : I ≠ 0 := fun h => hne (FractionalIdeal.coeToSubmodule_eq_bot.2 h)
  have h1 : (1 : E) ∈ ((I⁻¹ : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) : Submodule (𝓞 E) E) *
      (I : Submodule (𝓞 E) E) := by
    rw [← FractionalIdeal.coe_mul, inv_mul_cancel₀ hI]
    exact FractionalIdeal.one_mem_one _
  refine Submodule.mul_induction_on h1 (fun z hz a ha => ?_) hadd
  have hz' := (FractionalIdeal.mem_inv_iff hI).1 hz
  have hx : star z / β ∈ N := by
    rw [hN]
    intro b hb
    have h2 := hz' b hb
    rw [FractionalIdeal.mem_one_iff] at h2
    obtain ⟨s, hs⟩ := h2
    have h3 : IsIntegral ℤ (z * b) := hs ▸ s.2
    have e : star b * β * (star z / β) = star (z * b) := by
      rw [star_mul]; field_simp
    rw [e]; exact int_star h3
  have := hQ _ hx a ha
  have e : star (star z / β) * β * a = z * a := by
    rw [star_div₀, star_star, hβ]; field_simp
  rwa [e] at this
end GlobalTheory.PlaneSplit
