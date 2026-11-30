-- Prove2me | solution 1 for Eden.frequency_periodic_finiteTime_isGreatest
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:04:05.416856+00:00
-- url     : https://prove2.me/submissions/14d4a54a-910a-4296-9464-90174368277b

import Definitions.hex_a7.hex_e9.Def_Eden_FrequencyDimensions
import Definitions.hex_df.hex_1d.Def_Eden_FrequencyAttractor
import Definitions.hex_1c.hex_00.Def_Eden_FrequencyUniqueness
import Mathlib.Topology.Instances.Rat
import Definitions.hex_8e.hex_07.Def_Eden_RationalFrequency
import Theorems.hex_27.hex_99.Thm_Eden_torus_subset_frequencyPeriodicSet
import Theorems.hex_e5.hex_c7.Thm_Eden_frequencyFiniteTimeDimension_bound_and_eq
import Theorems.hex_24.hex_e3.Thm_Eden_torus_nonempty
import Theorems.hex_f2.hex_04.Thm_Eden_torus_subset_attractor


set_option autoImplicit true
noncomputable section
open Set
open Eden
namespace Eden
theorem _root_.solution {c t : ℝ} (hc : 4 < c)
    (ν : ℚ) (ht : 0 < t) :
    IsGreatest (frequencyFiniteTimeDimension c ν t '' frequencyPeriodicSet c ν)
      (targetDimension c) := by
  constructor
  · obtain ⟨p, hp⟩ := torus_nonempty
    exact ⟨p, torus_subset_frequencyPeriodicSet c ν hp,
      (frequencyFiniteTimeDimension_bound_and_eq hc ν ht (torus_subset_attractor hp)).2.mpr hp⟩
  · rintro d ⟨p, hp, rfl⟩
    exact (frequencyFiniteTimeDimension_bound_and_eq hc ν ht hp.1).1
end Eden
