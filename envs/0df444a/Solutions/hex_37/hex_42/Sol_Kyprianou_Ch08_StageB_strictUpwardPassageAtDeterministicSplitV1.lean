-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.strictUpwardPassageAtDeterministicSplitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:43:15.318309+00:00
-- url     : https://prove2.me/submissions/ebb75a70-f90c-4f49-9e87-e800468114cd

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open Set Kyprianou.Ch08
open scoped NNReal

/-- Putting the observation time itself on the early side avoids needing any
assumption about the boundary value when the infimum is not attained. -/
theorem solution {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (a : ℝ) (t : ℝ≥0) :
    let early := ∃ u : ℝ≥0, 0 < u ∧ u ≤ t ∧ a < X u ω
    let shifted := fun (u : ℝ≥0) (z : Ω) => X (t + u) z - X t z
    (early → tauPlus X a ω ≤ (t : WithTop ℝ≥0)) ∧
      (tauPlus X a ω ≠ ⊤ ↔ early ∨ tauPlus shifted (a - X t ω) ω ≠ ⊤) := by
  have hfin (Y : ℝ≥0 → Ω → ℝ) (b : ℝ) :
      tauPlus Y b ω ≠ ⊤ ↔ ∃ u : ℝ≥0, 0 < u ∧ b < Y u ω := by
    unfold tauPlus
    rw [← lt_top_iff_ne_top, sInf_lt_iff]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl, hcross⟩, _⟩
      exact ⟨u, hu, hcross⟩
    · rintro ⟨u, hu, hcross⟩
      exact ⟨(u : WithTop ℝ≥0), ⟨u, hu, rfl, hcross⟩, WithTop.coe_lt_top u⟩
  dsimp only
  constructor
  · rintro ⟨u, hu, hut, hcross⟩
    apply le_trans (sInf_le (show (u : WithTop ℝ≥0) ∈ {s : WithTop ℝ≥0 |
      ∃ v : ℝ≥0, 0 < v ∧ (v : WithTop ℝ≥0) = s ∧ a < X v ω} from
        ⟨u, hu, rfl, hcross⟩))
    exact_mod_cast hut
  · rw [hfin, hfin]
    constructor
    · rintro ⟨u, hu, hcross⟩
      by_cases hut : u ≤ t
      · exact Or.inl ⟨u, hu, hut, hcross⟩
      · have htu : t < u := lt_of_not_ge hut
        apply Or.inr
        refine ⟨u - t, tsub_pos_iff_lt.mpr htu, ?_⟩
        rw [add_tsub_cancel_of_le htu.le]
        exact sub_lt_sub_right hcross _
    · rintro (⟨u, hu, _, hcross⟩ | ⟨s, hs, hcross⟩)
      · exact ⟨u, hu, hcross⟩
      · exact ⟨t + s, add_pos_of_nonneg_of_pos zero_le hs,
          (sub_lt_sub_iff_right _).mp hcross⟩
