-- Prove2me | solution 1 for Cycbp.nbr_push
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:37:38.664125+00:00
-- url     : https://prove2.me/submissions/a1c7f208-1406-4eba-b73e-153d1dbc7ac9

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

theorem Off.ne {u : V} (h : Off c u) (x : ℤ) : cyc hk c x ≠ u := h _

variable {G : SimpleGraph V} (hcyc : CycOf hk c G)
include hc hcyc

end Cyc

end Cycbp

open Cycbp
universe u

/-- The path `u, v, c_j, c_{j+1}, …, c_{j+k-3}`. -/
theorem solution {V : Type u} {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k) {S : SimpleGraph V}
    {c : Fin k → V} (hc : Function.Injective c) (hcyc : CycOf hk c S) {u v : V} (hu : Off c u)
    (hv : Off c v) (huv : S.Adj u v) {j : ℤ} (hvj : S.Adj v (cyc hk c j)) :
    (step k S).Adj u (cyc hk c (j + k - 3)) := by
  have hne : u ≠ v := S.ne_of_adj huv
  let f : ℕ → V := fun t => if t = 0 then u else if t = 1 then v else cyc hk c (j + t - 2)
  have f0 : f 0 = u := rfl
  have f1 : f 1 = v := rfl
  have f2 : ∀ t, 2 ≤ t → f t = cyc hk c (j + t - 2) := fun t ht => by
    simp only [f, show t ≠ 0 by omega, show t ≠ 1 by omega, ite_false]
  have hp : IsPathFn S k f u (cyc hk c (j + k - 3)) :=
    { pos := by omega
      start := f0
      stop := by
        rw [f2 _ (by omega)]
        congr 1
        push_cast [show 1 ≤ k by omega]
        ring
      adj := fun t ht => by
        rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with rfl | rfl | h1
        · rw [f0, f1]; exact huv
        · rw [f1, f2 2 le_rfl]; simpa using hvj
        · rw [f2 t h1, f2 (t + 1) (by omega)]
          have := hcyc (j + (t : ℤ) - 2)
          rwa [show j + (t : ℤ) - 2 + 1 = j + ((t + 1 : ℕ) : ℤ) - 2 by push_cast; ring] at this
      inj := fun t₁ t₂ h₁ h₂ e => by
        rcases (by omega : t₁ = 0 ∨ t₁ = 1 ∨ 2 ≤ t₁) with rfl | rfl | a1 <;>
          rcases (by omega : t₂ = 0 ∨ t₂ = 1 ∨ 2 ≤ t₂) with rfl | rfl | a2
        · rfl
        · rw [f0, f1] at e; exact absurd e hne
        · rw [f0, f2 _ a2] at e; exact absurd e.symm (hu.ne hk _)
        · rw [f0, f1] at e; exact absurd e.symm hne
        · rfl
        · rw [f1, f2 _ a2] at e; exact absurd e.symm (hv.ne hk _)
        · rw [f0, f2 _ a1] at e; exact absurd e (hu.ne hk _)
        · rw [f1, f2 _ a1] at e; exact absurd e (hv.ne hk _)
        · rw [f2 _ a1, f2 _ a2] at e
          have := cyc_inj hk hc (lo := j) (by omega) (by omega) (by omega) (by omega) e
          omega }
  exact Or.inr ⟨(hu.ne hk _).symm, hp.hasKPath⟩
