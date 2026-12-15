-- Prove2me | solution 1 for WassermanFaust.degreeCentralization_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:11:25.556804+00:00
-- url     : https://prove2.me/submissions/0473bbd4-f559-4f93-a575-374023c69bb2

import Mathlib
import Definitions.hex_f1.hex_a5.Def_WF_Centralization
import Theorems.hex_76.hex_52.Thm_WassermanFaust_eq_starGraph_of_sum_eq

section
open Finset SimpleGraph

namespace WassermanFaust

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma maxDegree_starGraph (r : V) : (starGraph r).maxDegree = Fintype.card V - 1 := by
  have h1 := (starGraph r).maxDegree_lt_card_verts
  have h2 := (starGraph r).degree_le_maxDegree r
  rw [degree_starGraph_center] at h2
  omega

/-- The star attains Freeman's bound. -/
theorem sum_maxDegree_sub_degree_starGraph (r : V) :
    degreeSpread (starGraph r) = (Fintype.card V - 1) * (Fintype.card V - 2) := by
  rw [degreeSpread, maxDegree_starGraph, ← add_sum_erase _ _ (mem_univ r),
    degree_starGraph_center, Nat.sub_self, zero_add,
    sum_congr rfl fun v hv => by rw [degree_starGraph_of_ne_center (ne_of_mem_erase hv)],
    sum_const, card_erase_of_mem (mem_univ r), card_univ, smul_eq_mul, Nat.sub_sub]

/-- The star has `C_D = 1` (for `g ≥ 3`). -/
theorem degreeCentralization_starGraph (hg : 3 ≤ Fintype.card V) (r : V) :
    degreeCentralization (starGraph r) = 1 := by
  unfold degreeCentralization
  rw [sum_maxDegree_sub_degree_starGraph, Nat.cast_mul]
  exact div_self (by
    have : (0 : ℝ) < (Fintype.card V - 1 : ℕ) := by exact_mod_cast (by omega : 0 < _)
    have : (0 : ℝ) < (Fintype.card V - 2 : ℕ) := by exact_mod_cast (by omega : 0 < _)
    positivity)

end WassermanFaust
end

open Finset SimpleGraph
open WassermanFaust
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
theorem solution (hg : 3 ≤ Fintype.card V) :
    degreeCentralization G = 1 ↔ ∃ r, G = starGraph r := by
  constructor
  · intro h
    apply eq_starGraph_of_sum_eq G hg
    unfold degreeCentralization at h
    have hpos : (0 : ℝ) < ((Fintype.card V - 1 : ℕ) * (Fintype.card V - 2 : ℕ) : ℝ) := by
      have : (0 : ℝ) < (Fintype.card V - 1 : ℕ) := by exact_mod_cast (by omega : 0 < _)
      have : (0 : ℝ) < (Fintype.card V - 2 : ℕ) := by exact_mod_cast (by omega : 0 < _)
      positivity
    rw [div_eq_one_iff_eq hpos.ne'] at h
    exact_mod_cast h
  · rintro ⟨r, rfl⟩
    convert degreeCentralization_starGraph hg r
