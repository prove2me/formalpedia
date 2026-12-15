-- Prove2me | solution 1 for ElliottHalberstam.sum_characterDiagonal_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:24:21.340094+00:00
-- url     : https://prove2.me/submissions/d3925f45-b393-43f8-b641-beda52739718

import Mathlib
import Definitions.hex_d6.hex_79.Def_EH_CharacterDiagonal
import Theorems.hex_c8.hex_1e.Thm_ElliottHalberstam_sum_ne_one_le_sum_divisors
import Theorems.hex_ad.hex_4a.Thm_ElliottHalberstam_sum_divisors_weight_le

section
open Finset ArithmeticFunction
open scoped Classical

namespace ElliottHalberstam

theorem primitiveEnergy_nonneg (x : ℝ) (d : ℕ) : 0 ≤ primitiveEnergy x d :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

end ElliottHalberstam
end

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam
theorem solution (x : ℝ) (D Q : ℕ) :
    ∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹ * characterDiagonal x D q ≤
      (∑ k ∈ Icc 1 Q, (k.totient : ℝ)⁻¹) *
        ∑ d ∈ Ioc (max 1 D) Q, (d.totient : ℝ)⁻¹ * primitiveEnergy x d := by
  let G : CharPair → ℝ := fun s ↦ if D < s.1 then ‖psiChar x s.2‖ ^ 2 else 0
  let P := fun d : ℕ ↦ if D < d then primitiveEnergy x d else 0
  have hG (s) : 0 ≤ G s := by unfold G; split <;> positivity
  have hP (d) : 0 ≤ P d := by
    unfold P
    split
    · exact primitiveEnergy_nonneg _ _
    · exact le_rfl
  have hq (q : ℕ) [NeZero q] :
      characterDiagonal x D q ≤ ∑ d ∈ q.divisors with 2 ≤ d, P d := by
    rw [characterDiagonal, dif_neg (NeZero.ne q)]
    calc
      _ = ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), G (primitivePair χ) := by
        rw [sum_filter]
        rfl
      _ ≤ _ := by
        refine (sum_ne_one_le_sum_divisors G hG).trans ?_
        refine sum_le_sum fun d _ ↦ ?_
        by_cases hd : D < d <;> simp [G, P, primitiveEnergy, hd]
  refine le_trans ?_ ((sum_divisors_weight_le Q P hP).trans (le_of_eq ?_))
  · refine sum_le_sum fun q h ↦ ?_
    have := (mem_Icc.mp h).1
    have : NeZero q := ⟨by omega⟩
    exact mul_le_mul_of_nonneg_left (hq q) (by positivity)
  · have hs : Ioc (max 1 D) Q = (Icc 2 Q).filter (D < ·) := by
      ext d; simp only [mem_Ioc, mem_filter, mem_Icc]; omega
    rw [hs, sum_filter]
    congr 1
    refine sum_congr rfl fun d _ ↦ ?_
    by_cases h : D < d <;> simp [P, h]
