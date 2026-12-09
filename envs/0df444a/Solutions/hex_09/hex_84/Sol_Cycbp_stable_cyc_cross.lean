-- Prove2me | solution 1 for Cycbp.stable_cyc_cross
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:39:40.219125+00:00
-- url     : https://prove2.me/submissions/2f339f81-d9f5-4a87-b466-cdc1593a3209

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend
import Theorems.hex_49.hex_7b.Thm_Cycbp_stable_two
import Theorems.hex_73.hex_76.Thm_Cycbp_cross_path
import Mathlib.Tactic.LinearCombination

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Coord

variable {k : ℕ}

theorem cv_eq_iff (hk : 0 < k) {x y : ℤ} : cv hk x = cv hk y ↔ x % k = y % k := by
  rw [Fin.ext_iff, ← cv_val hk x, ← cv_val hk y]
  omega

end Coord

namespace Blk

end Blk

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {k : ℕ}

theorem cv_eq_of_dvd (hk : 0 < k) {a b : ℤ} (h : (k : ℤ) ∣ a - b) : cv hk a = cv hk b :=
  (cv_eq_iff hk).mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h))

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

section Cyc

variable (hk : 0 < k) {c : Fin k → V} (hc : Function.Injective c)

/-- Representatives that differ by a small multiple of `k` name the same cycle vertex. -/
theorem cyc_shift {x y : ℤ} (h : x = y ∨ x = y + k ∨ x = y - k ∨ x = y + 2 * k ∨ x = y - 2 * k) :
    cyc hk c x = cyc hk c y := by
  unfold cyc
  congr 1
  apply cv_eq_of_dvd hk
  rcases h with h | h | h | h | h
  · exact ⟨0, by rw [h]; ring⟩
  · exact ⟨1, by rw [h]; ring⟩
  · exact ⟨-1, by rw [h]; ring⟩
  · exact ⟨2, by rw [h]; ring⟩
  · exact ⟨-2, by rw [h]; ring⟩

variable {G : SimpleGraph V} (hcyc : CycOf hk c G)
include hc hcyc

end Cyc

end Cycbp

open Cycbp
universe u

theorem solution {V : Type u} {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k) (heven : Even k)
    {S : SimpleGraph V} (hst : step k S = S) {c : Fin k → V} (hc : Function.Injective c)
    (hcyc : CycOf hk c S) {x : V} (hx : Off c x) {a : ℤ} (hxa : S.Adj x (cyc hk c a))
    {i j : ℤ} (hij : Odd (i - j)) : S.Adj (cyc hk c i) (cyc hk c j) := by
  obtain ⟨n, hn⟩ := heven
  have hnZ : (k : ℤ) = n + n := by exact_mod_cast hn
  set d := (i - j) % k with hd
  set q := (i - j) / k with hq
  have hdq : d + k * q = i - j := Int.emod_add_mul_ediv (i - j) k
  have hd0 : 0 ≤ d := Int.emod_nonneg _ (by omega)
  have hd1 : d < k := Int.emod_lt_of_pos _ (by omega)
  obtain ⟨mo, hmo⟩ := hij
  have hdodd : ∃ e : ℤ, d = 2 * e + 1 :=
    ⟨mo - n * q, by linear_combination hmo + hdq - q * hnZ⟩
  obtain ⟨e, he⟩ := hdodd
  have hzi : cyc hk c i = cyc hk c (j + d) := by
    unfold cyc; congr 1; apply cv_eq_of_dvd hk
    exact ⟨q, by linear_combination -hdq⟩
  rw [hzi]
  have two : ∀ t : ℤ, Even (t - a) → S.Adj x (cyc hk c t) := fun t ht =>
    stable_two hk hk4 ⟨n, hn⟩ hst hc hcyc hx hxa ht
  -- cycle edges
  by_cases h1 : d = 1
  · rw [h1]; exact (hcyc j).symm
  by_cases h2 : d = k - 1
  · rw [cyc_shift hk (x := j + d) (y := j - 1) (by omega)]
    have := hcyc (j - 1)
    rwa [show j - 1 + 1 = j by ring] at this
  rcases Int.even_or_odd (a - (j + 1)) with ⟨r, hr⟩ | ⟨r, hr⟩
  · -- `x` is in the class of `c_{j+1}`: path from `c_j`
    have := cross_path hk hc hcyc hx (p := j) (g := (k - 1 - d).toNat) (by omega) (by omega)
      (two _ ⟨-r - n + e + 1, by omega⟩) (two _ ⟨-r, by omega⟩)
    rw [hst, cyc_shift hk (x := j - ((k - 1 - d).toNat : ℤ) - 1) (y := j + d) (by omega)] at this
    exact this.symm
  · -- `x` is in the class of `c_j`: path from `c_{j+d}`
    have := cross_path hk hc hcyc hx (p := j + d) (g := (d - 1).toNat) (by omega) (by omega)
      (two _ ⟨-r, by omega⟩) (two _ ⟨e - r, by omega⟩)
    rwa [hst, show j + d - ((d - 1).toNat : ℤ) - 1 = j by omega] at this
