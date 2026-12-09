-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.measurableCompactPathSup
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:53:22.359649+00:00
-- url     : https://prove2.me/submissions/40533ce2-8a87-4999-a306-3be670e1ce61

import Theorems.hex_47.hex_5b.Thm_Kyprianou_Ch10_Exercise102Repair_right_open_observed_on_positive_rational
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

/-- The running supremum of a jointly measurable right-continuous path that
is bounded on compact intervals is jointly measurable. Test a strict level
using the current endpoint and a countable rational skeleton of its past. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (hm : Measurable (Function.uncurry X))
    (hR : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Ici t) t)
    (hBd : ∀ ω t, BddAbove (range (fun s : Icc (0 : ℝ≥0) t => X s.1 ω))) :
    Measurable (fun z : ℝ≥0 × Ω => ⨆ s : Icc (0 : ℝ≥0) z.1, X s.1 z.2) := by
  apply measurable_of_Ioi
  intro a
  let E : Set (ℝ≥0 × Ω) := {z | a < X z.1 z.2}
  let C (q : ℚ) : Set (ℝ≥0 × Ω) := {z | Real.toNNReal (q : ℝ) < z.1 ∧ a < X (Real.toNNReal (q : ℝ)) z.2}
  have he : (fun z : ℝ≥0 × Ω => ⨆ s : Icc (0 : ℝ≥0) z.1, X s.1 z.2) ⁻¹' Ioi a = E ∪ ⋃ q, C q := by
    ext z
    letI : Nonempty (Icc (0 : ℝ≥0) z.1) := ⟨⟨0,le_rfl,zero_le⟩⟩
    simp only [mem_preimage,mem_Ioi,mem_union,mem_iUnion]
    constructor
    · intro hz
      obtain ⟨s,hs⟩ : ∃ s : Icc (0 : ℝ≥0) z.1, a < X s.1 z.2 := (lt_ciSup_iff (hBd z.2 z.1)).mp hz
      rcases s.2.2.eq_or_lt with he | hp
      · exact Or.inl (by change a < X z.1 z.2; rwa [←he])
      · let G (u : ℝ≥0) := min ((z.1 : ℝ)-(u : ℝ)) (X u z.2-a)
        have hG (u : ℝ≥0) : ContinuousWithinAt G (Ici u) u :=
          (continuous_const.sub NNReal.continuous_coe).continuousWithinAt.min
            ((hR z.2 u).sub continuousWithinAt_const)
        have hlt : G s.1 ∈ Ioi 0 := lt_min (sub_pos.mpr (by exact_mod_cast hp)) (sub_pos.mpr hs)
        obtain ⟨q,_,_,hq⟩ := Kyprianou.Ch10.Exercise102Repair.right_open_observed_on_positive_rational
          G hG s.1 (Ioi 0) isOpen_Ioi hlt
        have H := (lt_min_iff.mp (show 0 < G (Real.toNNReal (q : ℝ)) from hq))
        exact Or.inr ⟨q, by exact_mod_cast sub_pos.mp H.1, sub_pos.mp H.2⟩
    · rintro (he | ⟨q,hq⟩)
      · exact (lt_ciSup_iff (hBd z.2 z.1)).mpr ⟨⟨z.1,zero_le,le_rfl⟩,he⟩
      · exact (lt_ciSup_iff (hBd z.2 z.1)).mpr
          ⟨⟨Real.toNNReal (q : ℝ),zero_le,hq.1.le⟩,hq.2⟩
  rw [he]
  refine (measurableSet_lt measurable_const hm).union (MeasurableSet.iUnion fun q => ?_)
  exact (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const (hm.comp (measurable_const.prodMk measurable_snd)))
