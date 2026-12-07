-- Prove2me | solution 2 for MeasureTheory.MonotoneClass.ofDynkinSystem_le_ofDynkinSystem_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:06:24.257481+00:00
-- url     : https://prove2.me/submissions/0e4c8efb-ae93-47b8-9b6c-83a87620f9c8

import Definitions.hex_4f.hex_88.Def_BrownianMotion_Auxiliary_SetAlgebra_F001
import Definitions.hex_3e.hex_85.Def_BrownianMotion_Auxiliary_SetAlgebra_F003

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
theorem solution {d₁ d₂ : DynkinSystem α} :
    ofDynkinSystem d₁ ≤ ofDynkinSystem d₂ ↔ d₁ ≤ d₂ := by 
  exact Iff.rfl
