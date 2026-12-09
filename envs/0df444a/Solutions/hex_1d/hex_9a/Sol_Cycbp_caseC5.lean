-- Prove2me | solution 1 for Cycbp.caseC5
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:32:29.501498+00:00
-- url     : https://prove2.me/submissions/5b288f44-7918-49ee-a075-89921a58f59b

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend
import Theorems.hex_8d.hex_90.Thm_Cycbp_mv_bridge_up
import Theorems.hex_04.hex_2f.Thm_Cycbp_mv_land_minus
import Theorems.hex_54.hex_f4.Thm_Cycbp_mv_land_plus

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

@[simp] theorem proc_zero (k : ℕ) (G : SimpleGraph V) : proc k G 0 = G := rfl

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

end Cycbp

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Mono

variable {V : Type u}

theorem le_proc (k : ℕ) (G : SimpleGraph V) (i : ℕ) : G ≤ proc k G i :=
  proc_mono k G (Nat.zero_le i)

end Mono

section Coord

variable {k : ℕ}

theorem cv_eq_iff (hk : 0 < k) {x y : ℤ} : cv hk x = cv hk y ↔ x % k = y % k := by
  rw [Fin.ext_iff, ← cv_val hk x, ← cv_val hk y]
  omega

/-- Every vertex has a representative in every window. -/
theorem exists_cv (hk : 0 < k) (u : Fin k) (lo : ℤ) : ∃ x, lo ≤ x ∧ x < lo + k ∧ cv hk x = u := by
  have h1 := Int.emod_nonneg ((u.val : ℤ) - lo) (show (k : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos ((u.val : ℤ) - lo) (show (0 : ℤ) < k by omega)
  refine ⟨lo + ((u.val : ℤ) - lo) % k, by omega, by omega, ?_⟩
  apply Fin.ext
  have : ((cv hk (lo + ((u.val : ℤ) - lo) % k)).val : ℤ) = u.val := by
    rw [cv_val, Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod,
      show lo + ((u.val : ℤ) - lo) = u.val by ring]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  exact_mod_cast this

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

theorem CycOf.mono {G G' : SimpleGraph V} (h : CycOf hk c G) (hle : G ≤ G') : CycOf hk c G' :=
  fun x => hle (h x)

theorem CycOf.proc {G : SimpleGraph V} (h : CycOf hk c G) (i : ℕ) : CycOf hk c (proc k G i) :=
  h.mono hk (le_proc k G i)

theorem Off.ne {u : V} (h : Off c u) (x : ℤ) : cyc hk c x ≠ u := h _

variable {G : SimpleGraph V} (hcyc : CycOf hk c G)
include hc hcyc

end Cyc

section Walk

variable (hk : 0 < k) {c : Fin k → V} (hc : Function.Injective c) {H : SimpleGraph V}
  (hcyc : CycOf hk c H)
include hc hcyc

omit hc hcyc in
/-- Every cycle index has a representative in every window. -/
theorem cyc_rep (y lo : ℤ) : ∃ z, lo ≤ z ∧ z < lo + k ∧ cyc hk c y = cyc hk c z := by
  obtain ⟨z, h0, h1, hz⟩ := exists_cv hk (cv hk y) lo
  exact ⟨z, h0, h1, by unfold cyc; rw [hz]⟩

end Walk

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

omit hc hcyc in
/-- **Case (C5)**, `k = 5`: `x`, `y` both off `C`, each adjacent to a vertex of `C`. -/
theorem solution (hk : 0 < 5) {c : Fin 5 → V} (hc : Function.Injective c) {H : SimpleGraph V}
    (hcyc : CycOf hk c H) {x y : V} (hx : Off c x) (hy : Off c y) (hxy : x ≠ y) {s s' : ℤ}
    (hxs : H.Adj x (cyc hk c s)) (hys : H.Adj y (cyc hk c s')) : (proc 5 H 2).Adj x y := by
  -- landing with ℓ = 1 along the path `x, c_s`
  have land1 : ∀ {u : V} {t : ℤ}, Off c u → H.Adj u (cyc hk c t) →
      (proc 5 H 1).Adj u (cyc hk c t) ∧ (proc 5 H 1).Adj u (cyc hk c (t + 2)) ∧
        (proc 5 H 1).Adj u (cyc hk c (t - 2)) := by
    intro u t hu hut
    let a : ℕ → V := fun i => if i = 0 then u else cyc hk c t
    have ha : IsPathFn H 2 a u (cyc hk c t) :=
      { pos := by omega
        start := rfl
        stop := rfl
        adj := fun i hi => by
          have : i = 0 := by omega
          subst this; exact hut
        inj := fun i j hi hj e => by
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
            rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
          · rfl
          · exact absurd e (hu.ne hk _).symm
          · exact absurd e.symm (hu.ne hk _).symm
          · rfl }
    have hoff : ∀ i, i < 1 → Off c (a i) := fun i hi => by
      have : i = 0 := by omega
      subst this; exact hu
    rw [proc_succ, proc_zero]
    refine ⟨le_step 5 H hut, ?_, ?_⟩
    · have := mv_land_plus hk hc hcyc (ℓ := 1) le_rfl (by omega) ha hoff
      rwa [show t + ((1 : ℕ) : ℤ) + 1 = t + 2 by push_cast; ring] at this
    · have := mv_land_minus hk hc hcyc (ℓ := 1) le_rfl (by omega) ha hoff
      rwa [show t - ((1 : ℕ) : ℤ) - 1 = t - 2 by push_cast; ring] at this
  obtain ⟨z, hz0, hz1, ez⟩ := cyc_rep hk (c := c) s 0
  obtain ⟨z', hz0', hz1', ez'⟩ := cyc_rep hk (c := c) s' 0
  rw [ez] at hxs
  rw [ez'] at hys
  obtain ⟨x0, x2, xm⟩ := land1 hx hxs
  obtain ⟨y0, y2, ym⟩ := land1 hy hys
  have br : ∀ {A B : ℤ}, (proc 5 H 1).Adj x (cyc hk c A) → (proc 5 H 1).Adj y (cyc hk c B) →
      (B = A - 3 ∨ B = A - 3 + 5 ∨ B = A - 3 - 5 ∨ B = A - 3 + 2 * 5 ∨ B = A - 3 - 2 * 5) →
      (proc 5 H 2).Adj x y := by
    intro A B hA hB e
    rw [cyc_shift hk (x := B) (y := A - 3) (by push_cast; omega)] at hB
    have := mv_bridge_up hk hc (hcyc.proc hk 1) le_rfl hx hy hxy hA hB
    rwa [← proc_succ] at this
  rcases (by omega : z - z' = -4 ∨ z - z' = -3 ∨ z - z' = -2 ∨ z - z' = -1 ∨ z - z' = 0 ∨
      z - z' = 1 ∨ z - z' = 2 ∨ z - z' = 3 ∨ z - z' = 4) with h | h | h | h | h | h | h | h | h
  · exact br x2 y0 (by omega)
  · exact br xm y2 (by omega)
  · exact br x0 y0 (by omega)
  · exact br x2 ym (by omega)
  · exact br x0 y2 (by omega)
  · exact br x2 y0 (by omega)
  · exact br xm y2 (by omega)
  · exact br x0 y0 (by omega)
  · exact br x2 ym (by omega)
