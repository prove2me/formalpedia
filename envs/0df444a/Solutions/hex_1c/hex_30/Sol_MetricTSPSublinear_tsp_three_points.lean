-- Prove2me | solution 1 for MetricTSPSublinear.tsp_three_points
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:37:27.582742+00:00
-- url     : https://prove2.me/submissions/c0b4b7aa-7613-4c0b-ae2b-6f92c49fb18f

import Theorems.hex_57.hex_49.Thm_MetricTSPSublinear_cutLP_triangle
import Definitions.hex_fa.hex_29.Def_MetricTSP_model

open MetricTSPSublinear in
theorem solution (d : Fin 3 → Fin 3 → ℝ) (hd : DoublingMST.IsMetric d) :
    MetricTSP.tspOpt d = d 0 1 + d 1 2 + d 2 0 ∧
      MetricTSP.tspOpt d = 2 * cutLP d Finset.univ := by
  have s01 := hd.2.1 0 1
  have s12 := hd.2.1 1 2
  have s02 := hd.2.1 0 2
  have z : ∀ u, d u u = 0 := fun u => (hd.1 u u).2 rfl
  have hper : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
      d a b + d b c + d c a = d 0 1 + d 1 2 + d 2 0 := by
    intro a b c hab hbc hac
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> linarith
  have htour : ∀ π : Equiv.Perm (Fin 3), MetricTSP.tourCost d π = d 0 1 + d 1 2 + d 2 0 := by
    intro π
    unfold MetricTSP.tourCost
    rw [Fin.sum_univ_three]
    have r0 : finRotate 3 0 = 1 := by decide
    have r1 : finRotate 3 1 = 2 := by decide
    have r2 : finRotate 3 2 = 0 := by decide
    rw [r0, r1, r2]
    exact hper _ _ _ (fun h => by simpa using π.injective h) (fun h => by simpa using π.injective h)
      (fun h => by simpa using π.injective h)
  have hT : MetricTSP.tspOpt d = d 0 1 + d 1 2 + d 2 0 := by
    unfold MetricTSP.tspOpt
    have : {t : ℝ | ∃ π : Equiv.Perm (Fin 3), t = MetricTSP.tourCost d π} = {d 0 1 + d 1 2 + d 2 0} := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨π, rfl⟩; exact htour π
      · rintro rfl; exact ⟨Equiv.refl _, (htour _).symm⟩
    rw [this, csInf_singleton]
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hK := cutLP_triangle d hd 0 1 2 (by decide) (by decide) (by decide)
  refine ⟨hT, ?_⟩
  rw [huniv, hK, hT]
  ring
