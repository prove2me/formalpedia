-- Prove2me | solution 1 for Cycbp.mv_two_up
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:26:19.460239+00:00
-- url     : https://prove2.me/submissions/4776ac81-8865-40de-a0f1-aee9f63caf66

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_f2.hex_a0.Thm_Cycbp_emod_inj

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Coord

variable {k : ℕ}

theorem cv_eq_iff (hk : 0 < k) {x y : ℤ} : cv hk x = cv hk y ↔ x % k = y % k := by
  rw [Fin.ext_iff, ← cv_val hk x, ← cv_val hk y]
  omega

theorem cv_inj (hk : 0 < k) {lo x y : ℤ} (hx0 : lo ≤ x) (hx1 : x < lo + k) (hy0 : lo ≤ y)
    (hy1 : y < lo + k) (h : cv hk x = cv hk y) : x = y :=
  emod_inj hk hx0 hx1 hy0 hy1 ((cv_eq_iff hk).mp h)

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

include hc in
theorem cyc_inj {lo x y : ℤ} (hx0 : lo ≤ x) (hx1 : x < lo + k) (hy0 : lo ≤ y) (hy1 : y < lo + k)
    (h : cyc hk c x = cyc hk c y) : x = y :=
  cv_inj hk hx0 hx1 hy0 hy1 (hc h)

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

theorem Off.ne {u : V} (h : Off c u) (x : ℤ) : cyc hk c x ≠ u := h _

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
variable (hk : 0 < k) {c : Fin k → V} (hc : Function.Injective c)
variable {G : SimpleGraph V} (hcyc : CycOf hk c G)
include hc hcyc

/-- **Move (ii), two-step**, `+2`: `u, c_j, c_{j-1}, …, c_{j-k+2}`. -/
theorem solution (hk3 : 3 ≤ k) {u : V} (hu : Off c u) {j : ℤ} (h : G.Adj u (cyc hk c j)) :
    (step k G).Adj u (cyc hk c (j + 2)) := by
  let f : ℕ → V := fun t => if t = 0 then u else cyc hk c (j + 1 - t)
  have f0 : f 0 = u := rfl
  have f1 : ∀ t, 1 ≤ t → f t = cyc hk c (j + 1 - t) := fun t ht => by
    simp only [f, show t ≠ 0 by omega, ite_false]
  have hp : IsPathFn G k f u (cyc hk c (j + 2)) :=
    { pos := by omega
      start := f0
      stop := by
        rw [f1 _ (by omega)]
        exact cyc_shift hk (by push_cast [show 1 ≤ k by omega]; omega)
      adj := fun t ht => by
        rcases (by omega : t = 0 ∨ 1 ≤ t) with rfl | h1
        · rw [f0, f1 1 le_rfl]; simpa using h
        · rw [f1 t h1, f1 (t + 1) (by omega)]
          have := (hcyc (j + 1 - ((t + 1 : ℕ) : ℤ))).symm
          rwa [show j + 1 - ((t + 1 : ℕ) : ℤ) + 1 = j + 1 - (t : ℤ) by push_cast; ring] at this
      inj := fun t₁ t₂ h₁ h₂ e => by
        rcases (by omega : t₁ = 0 ∨ 1 ≤ t₁) with rfl | a1 <;>
          rcases (by omega : t₂ = 0 ∨ 1 ≤ t₂) with rfl | a2
        · rfl
        · rw [f0, f1 _ a2] at e; exact absurd e.symm (hu.ne hk _)
        · rw [f0, f1 _ a1] at e; exact absurd e (hu.ne hk _)
        · rw [f1 _ a1, f1 _ a2] at e
          have := cyc_inj hk hc (lo := j + 2 - k) (by omega) (by omega) (by omega) (by omega) e
          omega }
  exact Or.inr ⟨(hu.ne hk _).symm, hp.hasKPath⟩
