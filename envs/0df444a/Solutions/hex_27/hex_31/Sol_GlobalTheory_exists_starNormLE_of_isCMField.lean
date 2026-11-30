-- Prove2me | solution 1 for GlobalTheory.exists_starNormLE_of_isCMField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:08:24.813668+00:00
-- url     : https://prove2.me/submissions/5e0477b9-a048-4b50-9aea-c300e4f9677f

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_d3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsStarNormLEOfIsCMField
import Theorems.hex_0e.hex_85.Thm_GlobalTheory_StarNormBound_rat_mem
import Theorems.hex_97.hex_25.Thm_GlobalTheory_StarNormBound_exists_rat_bound
import Theorems.hex_ed.hex_36.Thm_GlobalTheory_StarNormBound_exists_integral_sum
import Theorems.hex_21.hex_2b.Thm_GlobalTheory_StarNormBound_trace_conj_mul_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField
open GlobalTheory
open StarNormBound
namespace GlobalTheory
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E]
    [StarRing (NumberField.RingOfIntegers E)],
    (∀ a : NumberField.RingOfIntegers E, ((star a : NumberField.RingOfIntegers E) : E) =
      NumberField.IsCMField.complexConj E (a : E)) →
    ∀ a : NumberField.RingOfIntegers E, ∃ c : ℕ, GlobalTheory.StarNormLE a c := by
  intro E _ _ _ _ hstar a
  have hσ : ∀ x, ((IsCMField.complexConj E).restrictScalars ℚ) (((IsCMField.complexConj E).restrictScalars ℚ) x) = x :=
    fun x => IsCMField.complexConj_apply_apply E x
  have hp : ∀ x, x ≠ 0 → 0 < Algebra.trace ℚ E (((IsCMField.complexConj E).restrictScalars ℚ) x * x) :=
    fun x hx => trace_conj_mul_pos x hx
  obtain ⟨q, hq⟩ := exists_rat_bound ((IsCMField.complexConj E).restrictScalars ℚ) hσ hp (a : E)
  have hc : (((⌈q⌉₊ : ℕ) : ℚ) : E) - ((IsCMField.complexConj E).restrictScalars ℚ) a * a ∈
      normSums ((IsCMField.complexConj E).restrictScalars ℚ) := by
    have h : (((⌈q⌉₊ : ℕ) : ℚ) : E) - ((IsCMField.complexConj E).restrictScalars ℚ) a * a =
        ((((⌈q⌉₊ : ℕ) : ℚ) - q : ℚ) : E) + ((q : E) - ((IsCMField.complexConj E).restrictScalars ℚ) a * a) := by
      push_cast
      ring
    rw [h]
    exact add_mem (rat_mem _ (sub_nonneg.mpr (Nat.le_ceil q))) hq
  obtain ⟨m, r, b, hm, hb⟩ := exists_integral_sum _ hc
  refine ⟨m ^ 2 * ⌈q⌉₊, m, r, b, hm, ?_⟩
  apply RingOfIntegers.ext
  have hconj : ∀ z : E, ((IsCMField.complexConj E).restrictScalars ℚ) z = IsCMField.complexConj E z :=
    fun _ => rfl
  simp only [hconj] at hb
  push_cast at hb ⊢
  simp only [hstar]
  push_cast
  rw [map_mul, map_natCast]
  linear_combination (-1 : E) * hb
end GlobalTheory
