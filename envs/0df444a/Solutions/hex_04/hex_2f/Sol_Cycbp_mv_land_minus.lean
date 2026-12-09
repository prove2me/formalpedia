-- Prove2me | solution 1 for Cycbp.mv_land_minus
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:28:00.903794+00:00
-- url     : https://prove2.me/submissions/88097048-b455-4e31-884d-2e8a05cb386f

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

/-- **Move (i), landing**, `-`: `a_ℓ, …, a_1, c_s, c_{s+1}, …, c_{s+k-ℓ-1}`; the path `a` goes from `u`
(`t = 0`) to `c_s` (`t = ℓ`) with `a_0, …, a_{ℓ-1}` off the cycle. -/
theorem solution {u : V} {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ + 2 ≤ k) {s : ℤ} {a : ℕ → V}
    (ha : IsPathFn G (ℓ + 1) a u (cyc hk c s)) (hoff : ∀ t, t < ℓ → Off c (a t)) :
    (step k G).Adj u (cyc hk c (s - ℓ - 1)) := by
  let f : ℕ → V := fun t => if t < ℓ then a t else cyc hk c (s + t - ℓ)
  have f0 : ∀ t, t < ℓ → f t = a t := fun t ht => by simp only [f, ht, ite_true]
  have f1 : ∀ t, ℓ ≤ t → f t = cyc hk c (s + t - ℓ) := fun t ht => by
    simp only [f, show ¬ t < ℓ by omega, ite_false]
  have hp : IsPathFn G k f u (cyc hk c (s - ℓ - 1)) :=
    { pos := by omega
      start := by rw [f0 0 (by omega)]; exact ha.start
      stop := by
        rw [f1 _ (by omega)]
        exact cyc_shift hk (by push_cast [show 1 ≤ k by omega]; omega)
      adj := fun t ht => by
        rcases (by omega : t + 1 < ℓ ∨ t + 1 = ℓ ∨ ℓ ≤ t) with h1 | h1 | h1
        · rw [f0 t (by omega), f0 (t + 1) h1]; exact ha.adj t (by omega)
        · rw [f0 t (by omega), f1 (t + 1) (by omega)]
          have := ha.adj t (by omega)
          have hs : a ℓ = cyc hk c s := by have := ha.stop; rwa [show ℓ + 1 - 1 = ℓ by omega] at this
          rw [h1, hs] at this
          rwa [show s + ((t + 1 : ℕ) : ℤ) - ℓ = s by push_cast; omega]
        · rw [f1 t h1, f1 (t + 1) (by omega)]
          have := hcyc (s + (t : ℤ) - ℓ)
          rwa [show s + (t : ℤ) - ℓ + 1 = s + ((t + 1 : ℕ) : ℤ) - ℓ by push_cast; ring] at this
      inj := fun t₁ t₂ h₁ h₂ e => by
        rcases (by omega : t₁ < ℓ ∨ ℓ ≤ t₁) with a1 | a1 <;>
          rcases (by omega : t₂ < ℓ ∨ ℓ ≤ t₂) with a2 | a2
        · rw [f0 _ a1, f0 _ a2] at e; exact ha.inj _ _ (by omega) (by omega) e
        · rw [f0 _ a1, f1 _ a2] at e; exact absurd e.symm ((hoff _ a1).ne hk _)
        · rw [f1 _ a1, f0 _ a2] at e; exact absurd e ((hoff _ a2).ne hk _)
        · rw [f1 _ a1, f1 _ a2] at e
          have := cyc_inj hk hc (lo := s) (by omega) (by omega) (by omega) (by omega) e
          omega }
  have hu : Off c u := by rw [← ha.start]; exact hoff 0 (by omega)
  exact Or.inr ⟨(hu.ne hk _).symm, hp.hasKPath⟩
