-- Prove2me | solution 1 for OtterAMM.TwoSided.fact_25
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:20:11.491299+00:00
-- url     : https://prove2.me/submissions/79878a37-1204-4075-a43d-9f10e28d2ceb

import Mathlib
import Definitions.hex_d9.hex_f5.Def_OtterAMM_TwoSided_Curve
import Definitions.hex_d0.hex_54.Def_OtterAMM_TwoSided_Model
import Definitions.hex_e8.hex_5a.Def_OtterAMM_TwoSided_Properties

open OtterAMM.TwoSided in
theorem solution (mech : Mechanism) (π : OrderRule) (hπ : π.Admissible) :
    BuilderAsUserSP mech π → UIC mech π := by
  intro h O rep t i0 D dev hO ht hi0 hD hdev
  exact h O rep t i0 D dev (π (D ∪ O) (overlay D dev rep)) hO ht hi0 hD hdev
    (hπ _ _).1 (hπ _ _).2
