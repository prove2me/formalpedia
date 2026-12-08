-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailShiftPreimageDiffEqV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T08:49:59.147398+00:00
-- url     : https://prove2.me/submissions/7d54f640-7929-4ffa-a326-4d3d1e2520ae

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set
theorem solution
    (s : NNReal) (S T : Set (NNReal × ExcursionMarkV2)) :
    (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' (S \ T)) = (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' S) \ ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T))) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
