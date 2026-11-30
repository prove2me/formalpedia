-- Prove2me | solution 1 for Eden.asymptoticDimension_attractor_isGreatest
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:21:08.420935+00:00
-- url     : https://prove2.me/submissions/d9927cf1-84d6-4827-917e-5b52f08b7187

import Definitions.hex_3a.hex_bc.Def_Eden_SpectrumTable
import Definitions.hex_ec.hex_e9.Def_Eden_FiniteTimeDimension
import Definitions.hex_60.hex_65.Def_Eden_DimensionTable
import Theorems.hex_7b.hex_ce.Thm_Eden_asymptoticDimension_le_target
import Theorems.hex_66.hex_36.Thm_Eden_asymptoticDimension_on_torus
import Theorems.hex_24.hex_e3.Thm_Eden_torus_nonempty
import Theorems.hex_f2.hex_04.Thm_Eden_torus_subset_attractor


set_option autoImplicit true
noncomputable section
open Eden
namespace Eden
theorem _root_.solution {c : ℝ} (hc : 4 < c) :
    IsGreatest (asymptoticDimension c '' attractor) (targetDimension c) := by
  constructor
  · obtain ⟨p, hp⟩ := torus_nonempty
    exact ⟨p, torus_subset_attractor hp, asymptoticDimension_on_torus hc hp⟩
  · rintro d ⟨p, hp, rfl⟩
    exact asymptoticDimension_le_target hc p
end Eden
