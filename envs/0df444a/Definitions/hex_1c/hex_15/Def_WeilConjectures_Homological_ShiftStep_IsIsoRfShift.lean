-- Prove2me | Definitions.hex_1c.hex_15.Def_WeilConjectures_Homological_ShiftStep_IsIsoRfShift
-- name    : WeilConjectures_Homological_ShiftStep_IsIsoRfShift
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:54:03.844005+00:00
-- url     : https://prove2.me/theorems/1c15de19-e698-5267-a43c-74e9b35f7b64
-- title:
--   Invertibility of shift steps
-- statement:
--   The shift step `rfShift F` of a right derived functor $RF:D^+(\mathcal A)\to D^+(\mathcal B)$ is an isomorphism; so are the step given by a commutation with shifts and the composite of invertible steps.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8b.hex_ec.Def_WeilConjectures_Homological_ShiftStep_SingleStep
import Definitions.hex_35.hex_c8.Def_WeilConjectures_PoincareDuality_TraceFKDerivedSingleNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Invertibility of shift steps -/

set_option autoImplicit false

noncomputable section

open CategoryTheory
open WeilConjectures.TraceFormula.Additivity (rfShift)

namespace WeilConjectures.Homological

/-- The shift step of a right derived functor on `D⁺` is an isomorphism. -/
instance isIso_rfShift {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] (F : A ⥤ B) [F.Additive] :
    IsIso (rfShift F) :=
  NatIso.isIso_of_isIso_app _

variable {𝒞 𝒟 ℰ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [HasShift ℰ ℤ]

/-- The shift step given by a commutation with shifts is an isomorphism. -/
instance ShiftStep.isIso_ofCommShift (Φ : 𝒞 ⥤ 𝒟) [Φ.CommShift ℤ] : IsIso (ShiftStep.ofCommShift Φ) := by
  unfold ShiftStep.ofCommShift
  infer_instance

/-- The composite of invertible shift steps is invertible. -/
instance ShiftStep.isIso_comp {Φ : 𝒞 ⥤ 𝒟} {Ψ : 𝒟 ⥤ ℰ} (σ : ShiftStep Φ) (σ' : ShiftStep Ψ) [IsIso σ] [IsIso σ'] :
    IsIso (σ.comp σ') := by
  unfold ShiftStep.comp
  infer_instance

end WeilConjectures.Homological


