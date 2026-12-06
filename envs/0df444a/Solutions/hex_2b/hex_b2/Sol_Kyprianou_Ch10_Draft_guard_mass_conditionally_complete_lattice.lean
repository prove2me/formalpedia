-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_mass_conditionally_complete_lattice
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T06:51:19.442242+00:00
-- url     : https://prove2.me/submissions/e2ca5753-ddcf-41c6-a019-eeffd3a7efb8

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution :
    ∀ (s : Set Kyprianou.Ch10.Mass), s.Nonempty → BddBelow s → IsGLB s (sInf s) := by
  intro s hne hb
  exact ConditionallyCompleteLattice.isGLB_csInf s hne hb
