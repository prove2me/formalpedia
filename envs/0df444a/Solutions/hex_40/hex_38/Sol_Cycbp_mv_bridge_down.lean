-- Prove2me | solution 1 for Cycbp.mv_bridge_down
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:27:38.098947+00:00
-- url     : https://prove2.me/submissions/ee56bc03-5acd-4ed3-88f4-485b20243218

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

/-- **Move (iii), bridge**, `a' = a + 3`: `u, c_a, c_{a-1}, …, c_{a-k+3}, v`. -/
theorem solution (hk5 : 5 ≤ k) {u v : V} (hu : Off c u) (hv : Off c v) (huv : u ≠ v) {a : ℤ}
    (ha : G.Adj u (cyc hk c a)) (hb : G.Adj v (cyc hk c (a + 3))) : (step k G).Adj u v := by
  let f : ℕ → V := fun t => if t = 0 then u else if t < k - 1 then cyc hk c (a + 1 - t) else v
  have f0 : f 0 = u := rfl
  have f1 : ∀ t, 1 ≤ t → t < k - 1 → f t = cyc hk c (a + 1 - t) := fun t ht ht' => by
    simp only [f, show t ≠ 0 by omega, ite_false, ht', ite_true]
  have f2 : f (k - 1) = v := by simp only [f, show k - 1 ≠ 0 by omega, ite_false, lt_irrefl, ite_false]
  have hp : IsPathFn G k f u v :=
    { pos := by omega
      start := f0
      stop := f2
      adj := fun t ht => by
        rcases (by omega : t = 0 ∨ (1 ≤ t ∧ t + 2 < k) ∨ t + 2 = k) with rfl | h1 | h1
        · rw [f0, f1 1 le_rfl (by omega)]; simpa using ha
        · rw [f1 t h1.1 (by omega), f1 (t + 1) (by omega) (by omega)]
          have := (hcyc (a + 1 - ((t + 1 : ℕ) : ℤ))).symm
          rwa [show a + 1 - ((t + 1 : ℕ) : ℤ) + 1 = a + 1 - (t : ℤ) by push_cast; ring] at this
        · rw [f1 t (by omega) (by omega), show t + 1 = k - 1 by omega, f2]
          rw [cyc_shift hk (x := a + 1 - (t : ℤ)) (y := a + 3)
            (by right; right; left; push_cast [show 2 ≤ k by omega]; omega)]
          exact hb.symm
      inj := fun t₁ t₂ h₁ h₂ e => by
        rcases (by omega : t₁ = 0 ∨ (1 ≤ t₁ ∧ t₁ < k - 1) ∨ t₁ = k - 1) with rfl | a1 | rfl <;>
          rcases (by omega : t₂ = 0 ∨ (1 ≤ t₂ ∧ t₂ < k - 1) ∨ t₂ = k - 1) with rfl | a2 | rfl
        · rfl
        · rw [f0, f1 _ a2.1 a2.2] at e; exact absurd e.symm (hu.ne hk _)
        · rw [f0, f2] at e; exact absurd e huv
        · rw [f0, f1 _ a1.1 a1.2] at e; exact absurd e (hu.ne hk _)
        · rw [f1 _ a1.1 a1.2, f1 _ a2.1 a2.2] at e
          have := cyc_inj hk hc (lo := a + 3 - k) (by omega) (by omega) (by omega) (by omega) e
          omega
        · rw [f1 _ a1.1 a1.2, f2] at e; exact absurd e (hv.ne hk _)
        · rw [f0, f2] at e; exact absurd e.symm huv
        · rw [f1 _ a2.1 a2.2, f2] at e; exact absurd e.symm (hv.ne hk _)
        · rfl }
  exact Or.inr ⟨huv, hp.hasKPath⟩
