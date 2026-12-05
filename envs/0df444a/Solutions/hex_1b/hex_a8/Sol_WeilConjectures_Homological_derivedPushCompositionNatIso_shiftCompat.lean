-- Prove2me | solution 1 for WeilConjectures.Homological.derivedPushCompositionNatIso_shiftCompat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:38:43.328706+00:00
-- url     : https://prove2.me/submissions/9bf608b8-c70c-44f0-975f-1502ac1442b0

import Mathlib
import Definitions.hex_e3.hex_ce.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenNat
import Theorems.hex_e1.hex_6f.Thm_WeilConjectures_Homological_ShiftStep_Compat_symm
import Theorems.hex_f2.hex_9d.Thm_WeilConjectures_Homological_ShiftStep_Compat_trans
import Theorems.hex_76.hex_c4.Thm_WeilConjectures_Homological_ShiftStep_comp_app
import Theorems.hex_4b.hex_fa.Thm_WeilConjectures_Homological_rightDerivedCompositionNatIso_rfShift
import Theorems.hex_9f.hex_5d.Thm_WeilConjectures_Homological_rightDerivedOfNatIso_rfShift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.derivedPushCompositionNatIso_shiftCompat`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (rfShift)
open WeilConjectures.TraceFormula.Proj (injective_pushforward)
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedOfNatIso rightDerivedCompositionNatIso derivedPushCompositionNatIso)

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- The composition isomorphism of derived pushforwards is compatible with the shift step -/
theorem _root_.solution {X Y S : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ S) :
    ShiftStep.Compat (rfShift (smallEtalePushforward (f ≫ g)))
      (ShiftStep.comp (rfShift (smallEtalePushforward f)) (rfShift (smallEtalePushforward g)))
      (derivedPushCompositionNatIso f g).hom := by
  have : (smallEtalePushforward f).PreservesInjectiveObjects := ⟨fun {_} hI ↦ injective_pushforward f _⟩
  have hRa : ShiftStep.Compat (rfShift (smallEtalePushforward f ⋙ smallEtalePushforward g))
      (rfShift (smallEtalePushforward (f ≫ g))) (rightDerivedOfNatIso (smallEtalePushforwardComp f g)).hom :=
    fun K ↦ rightDerivedOfNatIso_rfShift _ K
  have hC : ShiftStep.Compat (rfShift (smallEtalePushforward f ⋙ smallEtalePushforward g))
      (ShiftStep.comp (rfShift (smallEtalePushforward f)) (rfShift (smallEtalePushforward g)))
      (rightDerivedCompositionNatIso (smallEtalePushforward f) (smallEtalePushforward g)).hom := by
    intro K
    rw [ShiftStep.comp_app]
    exact rightDerivedCompositionNatIso_rfShift _ _ K
  exact (ShiftStep.Compat.symm hRa).trans hC

end WeilConjectures.Homological
end

end
