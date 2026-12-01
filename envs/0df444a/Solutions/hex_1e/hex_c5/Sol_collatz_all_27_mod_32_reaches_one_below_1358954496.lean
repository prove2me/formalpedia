-- Prove2me | solution 1 for collatz_all_27_mod_32_reaches_one_below_1358954496
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-11-30T21:43:54.664736+00:00
-- url     : https://prove2.me/submissions/497f0945-95ad-4b49-924a-ae78a27ead8d

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate
import Theorems.hex_9e.hex_e8.Thm_collatz_reaches_syracuse_iterate
import Theorems.hex_27.hex_35.Thm_syracuse_coprime_to_six_reaches_one_below_1291845632
import Theorems.hex_dc.hex_79.Thm_syracuse_descent_27_mod96_1148307228_to_1349633883
import Theorems.hex_94.hex_22.Thm_syracuse_27_mod32_enters_basin_1291845632_to_1358954496
private theorem fiveSteps27 (u : ℕ) :
    collatzStep^[5] (32*u+27) = 36*u+31 := by
  have h₀ : collatzStep (32*u+27) = 96*u+82 := by
    simp only [collatzStep, Nat.even_iff]; split <;> omega
  have h₁ : collatzStep (96*u+82) = 48*u+41 := by
    simp only [collatzStep, Nat.even_iff]; split <;> omega
  have h₂ : collatzStep (48*u+41) = 144*u+124 := by
    simp only [collatzStep, Nat.even_iff]; split <;> omega
  have h₃ : collatzStep (144*u+124) = 72*u+62 := by
    simp only [collatzStep, Nat.even_iff]; split <;> omega
  have h₄ : collatzStep (72*u+62) = 36*u+31 := by
    simp only [collatzStep, Nat.even_iff]; split <;> omega
  rw [show 5=4+1 by rfl, Function.iterate_succ_apply, h₀,
      show 4=3+1 by rfl, Function.iterate_succ_apply, h₁,
      show 3=2+1 by rfl, Function.iterate_succ_apply, h₂,
      show 2=1+1 by rfl, Function.iterate_succ_apply, h₃]
  exact h₄



private theorem afterSyracuseOdd (v : ℕ) :
    0 < syracuseStep v ∧ ¬2 ∣ syracuseStep v ∧ ¬3 ∣ syracuseStep v := by
  have hp : 3*v+1 ≠ 0 := by omega
  refine ⟨Nat.ordCompl_pos 2 hp, Nat.not_dvd_ordCompl Nat.prime_two hp, ?_⟩
  intro h
  have := dvd_trans h (Nat.ordCompl_dvd (3*v+1) 2)
  omega

private theorem ordinaryReachesOneFromBasin (x : ℕ) (hp : 0<x) (hB : x<1291845632)
    (h₂ : ¬2∣x) (h₃ : ¬3∣x) : ∃ i : ℕ, collatzStep^[i] x = 1 := by
  obtain ⟨s, hs⟩ := syracuse_coprime_to_six_reaches_one_below_1291845632 x hp hB h₂ h₃
  obtain ⟨b, hb⟩ := collatz_reaches_syracuse_iterate x (by
    rintro ⟨u, hu⟩
    exact h₂ ⟨u, by omega⟩) s
  exact ⟨b, hb.trans hs⟩


private theorem reachesAfterPositiveSyracuseVisit (n t : ℕ) (hclass : n % 32 = 27)
    (hpos : 0 < t) (hx : syracuseStep^[t] n < 1291845632) :
    ∃ a : ℕ, collatzStep^[a] n = 1 := by
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨hp, h₂, h₃⟩ := afterSyracuseOdd (syracuseStep^[t] n)
    rw [← Function.iterate_succ_apply' syracuseStep t n] at hp h₂ h₃
    obtain ⟨i, hi⟩ := ordinaryReachesOneFromBasin _ hp hx h₂ h₃
    obtain ⟨j, hj⟩ := collatz_reaches_syracuse_iterate n
      (by simp only [Nat.even_iff]; omega) (t+1)
    exact ⟨i+j, by rw [Function.iterate_add_apply, hj, hi]⟩

theorem solution (n : ℕ) (hclass : n % 32 = 27) (hsmall : n < 1358954496) :
    ∃ i : ℕ, collatzStep^[i] n = 1 := by
  by_cases hhigh : 1291845632 ≤ n
  · obtain ⟨t, _, hx⟩ := syracuse_27_mod32_enters_basin_1291845632_to_1358954496 n hhigh hsmall hclass
    have hpos : 0 < t := by
      by_contra h
      have ht : t=0 := by omega
      subst t
      change n < 1291845632 at hx
      omega
    exact reachesAfterPositiveSyracuseVisit n t hclass hpos hx
  · by_cases hthree : 3 ∣ n
    · by_cases hlow : n < 1148307228
      · have h₅ : collatzStep^[5] n = 36*(n/32)+31 := by
          exact (congrArg (collatzStep^[5]) (show n=32*(n/32)+27 by omega)).trans
            (fiveSteps27 (n/32))
        obtain ⟨i, hi⟩ := ordinaryReachesOneFromBasin (36*(n/32)+31) (by omega)
          (by omega) (by omega) (by omega)
        exact ⟨i+5, by rw [Function.iterate_add_apply, h₅, hi]⟩
      · obtain ⟨t, _, hx, hxB⟩ := syracuse_descent_27_mod96_1148307228_to_1349633883
            n (by omega) (by omega) hclass hthree
        have hpos : 0 < t := by
          by_contra h
          have ht : t=0 := by omega
          subst t
          exact Nat.lt_irrefl n hx
        exact reachesAfterPositiveSyracuseVisit n t hclass hpos hxB
    · exact ordinaryReachesOneFromBasin n (by omega) (by omega) (by omega) hthree
