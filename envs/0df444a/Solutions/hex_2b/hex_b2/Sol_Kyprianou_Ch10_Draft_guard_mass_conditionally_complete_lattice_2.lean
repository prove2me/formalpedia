-- Prove2me | solution 2 for Kyprianou.Ch10.Draft.guard_mass_conditionally_complete_lattice
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T06:51:56.607752+00:00
-- url     : https://prove2.me/submissions/e710591f-8fbc-473e-9152-97cded95014d

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution :
    ∀ (s : Set Kyprianou.Ch10.Mass), s.Nonempty → BddBelow s → IsGLB s (sInf s) := by
  intro s hne hb
  exact ConditionallyCompleteLattice.isGLB_csInf s hne hb
