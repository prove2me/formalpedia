-- Prove2me | solution 4 for Kyprianou.Ch10.Draft.guard_mass_conditionally_complete_lattice
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T06:53:26.473639+00:00
-- url     : https://prove2.me/submissions/eb844566-6a0a-4038-b110-5aad5ba892f3

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution :
    ∀ (s : Set Kyprianou.Ch10.Mass), s.Nonempty → BddBelow s → IsGLB s (sInf s) := by
  intro s hne hb
  exact ConditionallyCompleteLattice.isGLB_csInf s hne hb
