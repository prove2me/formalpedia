-- Prove2me | solution 1 for Cycbp.caseB
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:31:12.51391+00:00
-- url     : https://prove2.me/submissions/0982ac0c-9c0f-45cb-868d-0e332b73f3f8

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend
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

end Cycbp

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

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

variable {G : SimpleGraph V} (hcyc : CycOf hk c G)
include hc hcyc

end Cyc

section Walk

variable (hk : 0 < k) {c : Fin k → V} (hc : Function.Injective c) {H : SimpleGraph V}
  (hcyc : CycOf hk c H)
include hc hcyc

/-- **Lemma "two-step walk".** From `u c_j ∈ H_r`, `u c_{j+β} ∈ H_{r+h-1}` for every `β ≢ ±1`. -/
theorem twostep (hk5 : 5 ≤ k) (hko : k % 2 = 1) {u : V} (hu : Off c u) {r : ℕ} {j : ℤ}
    (h : (proc k H r).Adj u (cyc hk c j)) {β : ℤ} (h0 : -2 * (k : ℤ) ≤ β) (h1 : β < 2 * k)
    (hn : NotPM1 k β) : (proc k H (r + (k - 3) / 2)).Adj u (cyc hk c (j + β)) := by
  obtain ⟨m, hm0, hm1, hβ⟩ := half hk5 hko h0 h1 hn
  have := walk hk hc hcyc (by omega) hu h ((k - 3) / 2) m (by omega) (by omega)
  rwa [cyc_shift hk (x := j + β) (y := j + 2 * m) (by omega)]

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

/-- **Case (B).** `x` off `C` with landing data, `y` on `C`. -/
theorem solution (hk5 : 5 ≤ k) (hko : k % 2 = 1) {x : V} (hx : Off c x) {ℓ : ℕ} {s : ℤ}
    (hl : Land hk (c := c) (H := H) x ℓ s) (a' : ℤ) :
    (proc k H ((k - 1) / 2)).Adj x (cyc hk c a') := by
  obtain ⟨z, hz0, hz1, ez⟩ := cyc_rep hk (c := c) a' s
  rw [ez]
  have hℓ := hl.1
  have hℓ' := hl.2.1
  obtain ⟨L1, L2⟩ := land_both hk hc hcyc hk5 hl
  have hT : (k - 1) / 2 = 1 + (k - 3) / 2 := by omega
  rcases (by unfold NotPM1; omega : NotPM1 k (z - (s + ℓ + 1)) ∨ NotPM1 k (z - (s - ℓ - 1))) with
    hn | hn
  · have := twostep hk hc hcyc hk5 hko hx L1 (by omega) (by omega) hn
    rwa [← hT, show s + ℓ + 1 + (z - (s + ℓ + 1)) = z by ring] at this
  · have := twostep hk hc hcyc hk5 hko hx L2 (by omega) (by omega) hn
    rwa [← hT, show s - ℓ - 1 + (z - (s - ℓ - 1)) = z by ring] at this
