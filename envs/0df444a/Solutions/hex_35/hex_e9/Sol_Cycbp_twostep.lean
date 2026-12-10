-- Prove2me | solution 1 for Cycbp.twostep
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T23:02:59.947881+00:00
-- url     : https://prove2.me/submissions/e1d0d1a8-8496-42dd-bddf-7a5025dd1a08

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend
import Theorems.hex_e5.hex_f6.Thm_Cycbp_half
import Theorems.hex_d1.hex_a8.Thm_Cycbp_walk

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
open SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
universe u
variable {V : Type u} {k : ℕ}
variable (hk : 0 < k) {c : Fin k → V} (hc : Function.Injective c) {H : SimpleGraph V}
  (hcyc : CycOf hk c H)
include hc hcyc

/-- **Lemma "two-step walk".** From `u c_j ∈ H_r`, `u c_{j+β} ∈ H_{r+h-1}` for every `β ≢ ±1`. -/
theorem solution (hk5 : 5 ≤ k) (hko : k % 2 = 1) {u : V} (hu : Off c u) {r : ℕ} {j : ℤ}
    (h : (proc k H r).Adj u (cyc hk c j)) {β : ℤ} (h0 : -2 * (k : ℤ) ≤ β) (h1 : β < 2 * k)
    (hn : NotPM1 k β) : (proc k H (r + (k - 3) / 2)).Adj u (cyc hk c (j + β)) := by
  obtain ⟨m, hm0, hm1, hβ⟩ := half hk5 hko h0 h1 hn
  have := walk hk hc hcyc (by omega) hu h ((k - 3) / 2) m (by omega) (by omega)
  rwa [cyc_shift hk (x := j + β) (y := j + 2 * m) (by omega)]
