-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailShiftPreimageEmptyEqV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:29:34.464983+00:00
-- url     : https://prove2.me/submissions/3ac846f2-69dc-4f3d-9b87-528d2cbc8717

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set
theorem solution
    (s : NNReal) :
    ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' (∅ : Set (NNReal × ExcursionMarkV2)) = ∅) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
