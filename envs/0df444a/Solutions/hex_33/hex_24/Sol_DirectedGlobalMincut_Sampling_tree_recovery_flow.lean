-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.tree_recovery_flow
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:13:05.214316+00:00
-- url     : https://prove2.me/submissions/958d1cbc-0944-414e-92f9-2d57d00179b0

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows
import Theorems.hex_e0.hex_a1.Thm_DirectedGlobalMincut_Sampling_claim_4_2

open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ) :
    ∃ g, DemandFlow (warmNetwork G r T q) g ∧ warmProjection G r T g = incidence T := by
  have hx : incidence T ∈ arborescencePolytope G r :=
    subset_convexHull ℝ _ ⟨T, hT, rfl⟩
  have hq : ∀ e, (0 : ℝ) ≤ incidence T e := fun e => by
    unfold incidence; split_ifs <;> norm_num
  obtain ⟨g, hg, hp⟩ := claim_4_2 G r T hT (incidence T) (incidence T) hq hx (fun _ => le_rfl)
  exact ⟨g, hg.1, hp⟩
