-- Prove2me | Definitions.hex_a0.hex_8b.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescentHeavy2
-- name    : WeilConjectures_TraceFormula_FinitenessRadGenDescentHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:34:19.455544+00:00
-- url     : https://prove2.me/theorems/a08bddba-5f49-57f6-bbd8-05aa4d113211
-- title:
--   Finitely many elements descend to a subfield
-- statement:
--   For a finite family of elements of the integral closure over $L_p$, there is a finite $S\subset L_p$ such that they all come from every intermediate field $E$ containing $S$ (`exists_finset_lift_family`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_09.hex_36.Thm_WeilConjectures_TraceFormula_Finiteness_exists_finset_lift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finitely many elements descend to a subfield -/

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false

variable (L : Type) [Field L] (C : Type) [CommRing C] [Algebra L C] [Algebra L[X] C]
  [IsScalarTower L L[X] C]

section Perfect

variable [IsDomain C] [Algebra.Smooth L C] (Lp : Type) [Field Lp] [Algebra L Lp]
  [IsPurelyInseparable L Lp]

end Perfect

section PerfectN

variable [IsDomain C] [Algebra.Smooth L C] (g : L[X]) (hgu : IsUnit (algebraMap L[X] C g))
  (hgi : ∀ c : C, ∃ n : ℕ, IsIntegral L[X] (algebraMap L[X] C g ^ n * c))
  (Lp : Type) [Field Lp] [Algebra L Lp] [IsPurelyInseparable L Lp] [PerfectField Lp]

end PerfectN

section Compare

variable (Lp : Type) [Field Lp] [Algebra L Lp] (E : Type) [Field E] [Algebra L E] [Algebra E Lp]
  [IsScalarTower L E Lp]

theorem exists_finset_lift_family (Y : Finset (integralClosure Lp[X] (BC L C Lp))) :
    ∃ S : Finset Lp, ∀ (E : Type) [Field E] [Algebra L E] [Algebra E Lp] [IsScalarTower L E Lp],
      (S : Set Lp) ⊆ Set.range (algebraMap E Lp) → ∀ y ∈ Y, ∃ z, thetaN L C Lp E z = y := by
  classical
  choose Sy hSy using fun y ↦ WeilConjectures.TraceFormula.Finiteness.exists_finset_lift L C Lp y
  refine ⟨Y.biUnion Sy, fun E _ _ _ _ hS y hy ↦ hSy y E (subset_trans ?_ hS)⟩
  intro a ha
  exact Finset.mem_biUnion.mpr ⟨y, hy, ha⟩

end Compare

section Main

variable (Lp : Type) [Field Lp] [Algebra L Lp] (E : Type) [Field E] [Algebra L E] [Algebra E Lp]
  [IsScalarTower L E Lp]

end Main

end WeilConjectures.TraceFormula.Finiteness


