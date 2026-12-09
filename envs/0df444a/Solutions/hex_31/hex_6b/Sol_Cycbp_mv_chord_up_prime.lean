-- Prove2me | solution 1 for Cycbp.mv_chord_up_prime
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:28:46.574013+00:00
-- url     : https://prove2.me/submissions/9f98729c-45cd-47bb-9167-070b433cc2c8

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

/-- **Move (iv), chord**, first form, with `v = u + g`, `1 ≤ g ≤ k-2`:
`c_{u+1}, …, c_{u+g}, w, c_u, c_{u-1}, …, c_{u-(k-g-2)}`. -/
theorem solution (hk3 : 3 ≤ k) {w : V} (hw : Off c w) {p : ℤ} {g : ℕ} (hg1 : 1 ≤ g)
    (hg : g + 2 ≤ k) (h1 : G.Adj w (cyc hk c p)) (h2 : G.Adj w (cyc hk c (p + g))) :
    (step k G).Adj (cyc hk c (p + 1)) (cyc hk c (p + g + 2)) := by
  let f : ℕ → V := fun t => if t < g then cyc hk c (p + 1 + t) else if t = g then w
    else cyc hk c (p + g + 1 - t)
  have f0 : ∀ t, t < g → f t = cyc hk c (p + 1 + t) := fun t ht => by simp only [f, ht, ite_true]
  have fg : f g = w := by simp only [f, lt_irrefl, ite_false, ite_true]
  have f1 : ∀ t, g < t → f t = cyc hk c (p + g + 1 - t) := fun t ht => by
    simp only [f, show ¬ t < g by omega, show t ≠ g by omega, ite_false]
  have hp : IsPathFn G k f (cyc hk c (p + 1)) (cyc hk c (p + g + 2)) :=
    { pos := by omega
      start := by rw [f0 0 (by omega)]; simp
      stop := by
        rw [f1 _ (by omega)]
        exact cyc_shift hk (by push_cast [show 1 ≤ k by omega]; omega)
      adj := fun t ht => by
        rcases (by omega : t + 1 < g ∨ t + 1 = g ∨ t = g ∨ g < t) with a1 | a1 | a1 | a1
        · rw [f0 t (by omega), f0 (t + 1) a1]
          have := hcyc (p + 1 + (t : ℤ))
          rwa [show p + 1 + (t : ℤ) + 1 = p + 1 + ((t + 1 : ℕ) : ℤ) by push_cast; ring] at this
        · rw [f0 t (by omega), a1, fg]
          rw [show p + 1 + (t : ℤ) = p + g by omega]
          exact h2.symm
        · rw [a1, fg, f1 (g + 1) (by omega)]
          rw [show p + g + 1 - ((g + 1 : ℕ) : ℤ) = p by push_cast; ring]
          exact h1
        · rw [f1 t a1, f1 (t + 1) (by omega)]
          have := (hcyc (p + g + 1 - ((t + 1 : ℕ) : ℤ))).symm
          rwa [show p + g + 1 - ((t + 1 : ℕ) : ℤ) + 1 = p + g + 1 - (t : ℤ) by push_cast; ring]
            at this
      inj := fun t₁ t₂ h₁ h₂ e => by
        rcases (by omega : t₁ < g ∨ t₁ = g ∨ g < t₁) with a1 | a1 | a1 <;>
          rcases (by omega : t₂ < g ∨ t₂ = g ∨ g < t₂) with a2 | a2 | a2
        · rw [f0 _ a1, f0 _ a2] at e
          have := cyc_inj hk hc (lo := p + g + 2 - k) (by omega) (by omega) (by omega) (by omega) e
          omega
        · rw [f0 _ a1, a2, fg] at e; exact absurd e (hw.ne hk _)
        · rw [f0 _ a1, f1 _ a2] at e
          have := cyc_inj hk hc (lo := p + g + 2 - k) (by omega) (by omega) (by omega) (by omega) e
          omega
        · rw [a1, fg, f0 _ a2] at e; exact absurd e.symm (hw.ne hk _)
        · omega
        · rw [a1, fg, f1 _ a2] at e; exact absurd e.symm (hw.ne hk _)
        · rw [f1 _ a1, f0 _ a2] at e
          have := cyc_inj hk hc (lo := p + g + 2 - k) (by omega) (by omega) (by omega) (by omega) e
          omega
        · rw [f1 _ a1, a2, fg] at e; exact absurd e (hw.ne hk _)
        · rw [f1 _ a1, f1 _ a2] at e
          have := cyc_inj hk hc (lo := p + g + 2 - k) (by omega) (by omega) (by omega) (by omega) e
          omega }
  have hne : cyc hk c (p + 1) ≠ cyc hk c (p + g + 2) := fun e => by
    have := cyc_inj hk hc (lo := p + 1) (by omega) (by omega) (by omega) (by omega) e
    omega
  exact Or.inr ⟨hne, hp.hasKPath⟩
