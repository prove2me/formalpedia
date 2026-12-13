-- Prove2me | solution 2 for HADA.seed_measurableSet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:18.71769+00:00
-- url     : https://prove2.me/submissions/3af86719-091c-4d74-bf2e-256335909cff

import Mathlib
import Definitions.hex_bd.hex_8a.Def_HADA_Defs

set_option autoImplicit false

open MeasureTheory IsRandomnessNecessaryADA.Plain
open HADA
theorem solution (C : Type) [Fintype C] (M : ℕ) (A : Set (C → Fin M → ℤ)) :
    MeasurableSet A := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
