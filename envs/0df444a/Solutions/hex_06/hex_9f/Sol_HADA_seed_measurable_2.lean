-- Prove2me | solution 2 for HADA.seed_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:32.423939+00:00
-- url     : https://prove2.me/submissions/d65009d9-3e8f-4ddb-9025-bb8f5114aa9a

import Mathlib
import Definitions.hex_bd.hex_8a.Def_HADA_Defs

set_option autoImplicit false

open MeasureTheory IsRandomnessNecessaryADA.Plain
open HADA
theorem solution (C : Type) [Fintype C] (M : ℕ) {β : Type} [MeasurableSpace β]
    (f : (C → Fin M → ℤ) → β) : Measurable f := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
