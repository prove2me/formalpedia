-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.liftValidIndexedExcursionV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:51:08.244132+00:00
-- url     : https://prove2.me/submissions/29c8b0ba-fca2-41ce-9ced-14379c7d0b75

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

/-- Every valid indexed datum lifts to the canonical excursion subtype. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (s : NNReal) (w : Omega)
    (z : ExcursionMarkDataV2)
    (hz : indexedExcursionDataV2 X L s w = some z)
    (hv : ValidExcursionMarkV2 z) :
    ∃ m : ExcursionMarkV2, m.val = z ∧ indexedExcursionV2 X L s w = some m := by
  classical
  refine ⟨⟨z, hv⟩, rfl, ?_⟩
  simp [indexedExcursionV2, hz, hv]
