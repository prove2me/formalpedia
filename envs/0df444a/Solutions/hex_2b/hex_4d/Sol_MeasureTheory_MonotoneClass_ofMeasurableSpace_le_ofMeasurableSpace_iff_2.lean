-- Prove2me | solution 2 for MeasureTheory.MonotoneClass.ofMeasurableSpace_le_ofMeasurableSpace_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:07:07.096929+00:00
-- url     : https://prove2.me/submissions/6d0e0b41-b33b-40ef-8d2c-bc2a232ef8b1

import Definitions.hex_4f.hex_88.Def_BrownianMotion_Auxiliary_SetAlgebra_F001
import Definitions.hex_a2.hex_47.Def_BrownianMotion_Auxiliary_SetAlgebra_F004

/-
Copyright (c) 2024 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/


open MeasurableSpace Set

open MeasureTheory

variable {α : Type*}

/-
This file is ready to be upstreamed to Mathlilb almost as it is, just move the PiSystem section to
the Mathlib.MeasureTheory.PiSystem file, the rest can be put at the end of
Mathlib.MeasureTheory.SetAlgebra as it is.
Remember to update the docstrings of the Mathlib files accordingly.
-/

open MeasureTheory.MonotoneClass

variable (C : MonotoneClass α)

section PiSystem

-- TODO: put this in Mathlib.MeasureTheory.PiSystem perhaps, just after
-- `MeasurableSpace.DynkinSystem.has_diff`

variable {α : Type*} (d : DynkinSystem α)

end PiSystem
theorem solution {m₁ m₂ : MeasurableSpace α} :
    ofMeasurableSpace m₁ ≤ ofMeasurableSpace m₂ ↔ m₁ ≤ m₂ := by 
  exact Iff.rfl
