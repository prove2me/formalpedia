-- Prove2me | solution 1 for DownwardClosedDelegationCore.downward_closed_and_delegation_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:01:49.012734+00:00
-- url     : https://prove2.me/submissions/4b8dc61c-2f4c-46ed-8c63-496a7ce5dcaa

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q

open DownwardClosedDelegationCore

theorem solution {U : Type}
    (F1 F2 : (U → Prop) → Prop)
    (h1 : ∀ A B, F1 B → (∀ x, A x → B x) → F1 A)
    (h2 : ∀ A B, F2 B → (∀ x, A x → B x) → F2 A)
    (S : Int) (hS : 1 ≤ S) :
    (∀ A B, (F1 B ∧ F2 B) → (∀ x, A x → B x) → (F1 A ∧ F2 A)) ∧
    ((3 * 70) * S < (29 * 10) * S ∧
     (29 * 61) * S < (30 * 70) * S ∧
     (30 * 1011) * S < (500 * 61) * S ∧
     (500 * 10110) * S < (5011 * 1011) * S ∧
     (5011 * 2) * S < (1 * 10110) * S) := by
  refine ⟨fun A B ⟨hb1, hb2⟩ hsub => ⟨h1 A B hb1 hsub, h2 A B hb2 hsub⟩, ?_⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩
