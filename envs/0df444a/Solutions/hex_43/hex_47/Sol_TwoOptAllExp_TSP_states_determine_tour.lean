-- Prove2me | solution 1 for TwoOptAllExp.TSP.states_determine_tour
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:42:24.746851+00:00
-- url     : https://prove2.me/submissions/789bf575-e1c2-4002-9d90-866d5e21fa28

import Mathlib
import Theorems.hex_95.hex_fd.Thm_TwoOptAllExp_TSP_tour_structure
import Theorems.hex_0c.hex_4e.Thm_TwoOptAllExp_TSP_tourOf_isTour
import Theorems.hex_8e.hex_18.Thm_TwoOptAllExp_TSP_statesOf_tourOf
import Theorems.hex_91.hex_7e.Thm_TwoOptAllExp_TSP_tau0_eq
import Definitions.hex_70.hex_7c.Def_TwoOptAllExp_TSP_OA_Basic
import Definitions.hex_21.hex_01.Def_TwoOptAllExp_TSP_States

namespace TwoOptAllExp.TSP

theorem states_determine_tour_proof (n : ℕ) (hn : 1 ≤ n) :
    (∀ H : Finset (Sym2 (Vtx n)), IsTourOf (G n) H →
      IsAssignment n (statesOf n H) ∧ tourOf n (statesOf n H) = H) ∧
    (∀ s : Var → ℕ, IsAssignment n s → ValidStates n s → statesOf n (tourOf n s) = s) ∧
    (∀ v : Var, statesOf n (tau0 n) v = 0) := by
  refine ⟨fun H hH => ⟨(tour_structure n hn H hH).1, (tour_structure n hn H hH).2.2⟩,
    fun s hs _ => statesOf_tourOf n hn s hs, fun v => ?_⟩
  have hz : IsAssignment n (fun _ => 0) := fun v => ⟨fun _ => by cases v <;> simp [Var.numValues], fun _ => rfl⟩
  rw [tau0_eq n hn, statesOf_tourOf n hn _ hz]

end TwoOptAllExp.TSP

open TwoOptAllExp.TSP in
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (∀ H : Finset (Sym2 (Vtx n)), IsTourOf (G n) H →
      IsAssignment n (statesOf n H) ∧ tourOf n (statesOf n H) = H) ∧
    (∀ s : Var → ℕ, IsAssignment n s → ValidStates n s → statesOf n (tourOf n s) = s) ∧
    (∀ v : Var, statesOf n (tau0 n) v = 0) := by
  apply TwoOptAllExp.TSP.states_determine_tour_proof <;> assumption
