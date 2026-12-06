-- Prove2me | solution 1 for OtterAMM.TwoSided.fact_26
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:21:31.827102+00:00
-- url     : https://prove2.me/submissions/d727ff09-2972-414f-b13a-98eb5286d622

import Mathlib
import Definitions.hex_d9.hex_f5.Def_OtterAMM_TwoSided_Curve
import Definitions.hex_d0.hex_54.Def_OtterAMM_TwoSided_Model
import Definitions.hex_e8.hex_5a.Def_OtterAMM_TwoSided_Properties

open OtterAMM.TwoSided in
theorem solution (mech : Mechanism) (π : OrderRule) (hπ : π.Admissible)
    (hord : OrderInsensitive mech) :
    UIC mech π ↔ BuilderAsUserSP mech π := by
  constructor
  · intro h O rep t i0 D dev l hO ht hi0 hD hdev hl hlS
    have hp : l.Perm (π (D ∪ O) (overlay D dev rep)) :=
      List.perm_of_nodup_nodup_toFinset_eq hl (hπ _ _).1 (hlS.trans (hπ _ _).2.symm)
    rw [hord _ _ _ hp]
    exact h O rep t i0 D dev hO ht hi0 hD hdev
  · intro h O rep t i0 D dev hO ht hi0 hD hdev
    exact h O rep t i0 D dev (π (D ∪ O) (overlay D dev rep)) hO ht hi0 hD hdev
      (hπ _ _).1 (hπ _ _).2
