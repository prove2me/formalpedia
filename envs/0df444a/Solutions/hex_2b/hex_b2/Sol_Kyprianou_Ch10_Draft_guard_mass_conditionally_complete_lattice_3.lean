-- Prove2me | solution 3 for Kyprianou.Ch10.Draft.guard_mass_conditionally_complete_lattice
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T06:52:09.174782+00:00
-- url     : https://prove2.me/submissions/e2670c0e-1d63-48a9-80fe-f3e55e1f65c7

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution :
    ∀ (s : Set Kyprianou.Ch10.Mass), s.Nonempty → BddBelow s → IsGLB s (sInf s) := by
  intro s hne hb
  exact ConditionallyCompleteLattice.isGLB_csInf s hne hb
