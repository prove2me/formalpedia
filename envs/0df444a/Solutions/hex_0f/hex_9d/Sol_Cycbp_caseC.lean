-- Prove2me | solution 1 for Cycbp.caseC
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:31:46.026151+00:00
-- url     : https://prove2.me/submissions/844477ef-123c-44da-ac06-a57038ada9db

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend
import Theorems.hex_8d.hex_90.Thm_Cycbp_mv_bridge_up
import Theorems.hex_40.hex_38.Thm_Cycbp_mv_bridge_down
import Theorems.hex_04.hex_2f.Thm_Cycbp_mv_land_minus
import Theorems.hex_54.hex_f4.Thm_Cycbp_mv_land_plus
import Theorems.hex_e5.hex_f6.Thm_Cycbp_half
import Theorems.hex_d1.hex_a8.Thm_Cycbp_walk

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

/-- Move (i) from landing data, both directions, in `H_1`. -/
theorem land_both (_hk5 : 5 ≤ k) {x : V} {ℓ : ℕ} {s : ℤ} (hl : Land hk (c := c) (H := H) x ℓ s) :
    (proc k H 1).Adj x (cyc hk c (s + ℓ + 1)) ∧ (proc k H 1).Adj x (cyc hk c (s - ℓ - 1)) := by
  obtain ⟨h1, h2, a, ha, hoff⟩ := hl
  rw [proc_succ, proc_zero]
  exact ⟨mv_land_plus hk hc hcyc h1 (by omega) ha hoff, mv_land_minus hk hc hcyc h1 (by omega) ha hoff⟩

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

/-- **Case (C)**, `k ≥ 7`: `x`, `y` both off `C` with landing data. -/
theorem solution (hk7 : 7 ≤ k) (hko : k % 2 = 1) {x y : V} (hx : Off c x) (hy : Off c y) (hxy : x ≠ y)
    {ℓ ℓ' : ℕ} {s s' : ℤ} (hlx : Land hk (c := c) (H := H) x ℓ s)
    (hly : Land hk (c := c) (H := H) y ℓ' s') : (proc k H ((k - 1) / 2)).Adj x y := by
  have hk5 : 5 ≤ k := by omega
  obtain ⟨A, hA0, hA1, eA⟩ := cyc_rep hk (c := c) (s + (ℓ : ℤ) + 1) 0
  obtain ⟨B, hB0, hB1, eB⟩ := cyc_rep hk (c := c) (s' + (ℓ' : ℤ) + 1) 0
  have LA := (land_both hk hc hcyc hk5 hlx).1
  have LB := (land_both hk hc hcyc hk5 hly).1
  rw [eA] at LA
  rw [eB] at LB
  have hq : 2 + (k - 1) / 4 ≤ (k - 1) / 2 := by omega
  rcases (by unfold NotPM1; omega : NotPM1 k (A - B - 3) ∨ NotPM1 k (A - B + 3)) with hn | hn
  · obtain ⟨m, hm0, hm1, hβ⟩ := half hk5 hko (β := A - B - 3) (by omega) (by omega) hn
    have Wx := walk hk hc hcyc (by omega) hx LA ((k - 1) / 4) (-(m / 2)) (by omega) (by omega)
    have Wy := walk hk hc hcyc (by omega) hy LB ((k - 1) / 4) (m - m / 2) (by omega) (by omega)
    rw [cyc_shift hk (x := B + 2 * (m - m / 2)) (y := A + 2 * -(m / 2) - 3) (by omega)] at Wy
    have := mv_bridge_up hk hc (hcyc.proc hk _) hk5 hx hy hxy Wx Wy
    rw [← proc_succ] at this
    exact proc_mono k H (by omega) this
  · obtain ⟨m, hm0, hm1, hβ⟩ := half hk5 hko (β := A - B + 3) (by omega) (by omega) hn
    have Wx := walk hk hc hcyc (by omega) hx LA ((k - 1) / 4) (-(m / 2)) (by omega) (by omega)
    have Wy := walk hk hc hcyc (by omega) hy LB ((k - 1) / 4) (m - m / 2) (by omega) (by omega)
    rw [cyc_shift hk (x := B + 2 * (m - m / 2)) (y := A + 2 * -(m / 2) + 3) (by omega)] at Wy
    have := mv_bridge_down hk hc (hcyc.proc hk _) hk5 hx hy hxy Wx Wy
    rw [← proc_succ] at this
    exact proc_mono k H (by omega) this
