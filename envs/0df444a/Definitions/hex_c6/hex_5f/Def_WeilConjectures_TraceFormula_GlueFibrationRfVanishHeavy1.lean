-- Prove2me | Definitions.hex_c6.hex_5f.Def_WeilConjectures_TraceFormula_GlueFibrationRfVanishHeavy1
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfVanishHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T08:06:26.971771+00:00
-- url     : https://prove2.me/theorems/c65f8945-6a5e-5adc-8921-d76edeee9007
-- title:
--   Vanishing over a closed subset for complexes bounded above
-- statement:
--   If `GoodV` holds for single objects satisfying `VanishOver`, it holds for every $K\le b$ whose cohomology objects satisfy `VanishOver` (`GoodV.of_isLE`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_4c.hex_0f.Thm_WeilConjectures_TraceFormula_Glue_GoodV_of_bounded

attribute [local instance] WeilConjectures.TraceFormula.Glue.sheafFiber_additive_RfV

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Vanishing over a closed subset for complexes bounded above -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open FiniteFields.Etale Opposite Abelian ZeroObject
open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Ab

variable {X Y Z : Scheme.{0}} (g : X ⟶ Y) (iZ : Z ⟶ Y)

variable {g iZ}

theorem GoodV.of_isLE (h0 : ∀ G, VanishOver g iZ G →
      GoodV g iZ ((DerivedCategory.Plus.singleFunctor _ 0).obj G))
    (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (b : ℤ) [K.IsLE b]
    (hK : ∀ i, VanishOver g iZ ((DerivedCategory.Plus.homologyFunctor _ i).obj K)) :
    GoodV g iZ K := by
  obtain ⟨a, ha⟩ := K.2
  have : K.IsGE a := (K.isGE_ι_obj_iff a).1 ha
  obtain ⟨a', ha'a, ha'b⟩ : ∃ a' : ℤ, a' ≤ a ∧ a' ≤ b := ⟨min a b, min_le_left _ _, min_le_right _ _⟩
  have : K.IsGE a' := (DerivedCategory.Plus.TStructure.t).isGE_of_ge K a' a ha'a
  have hd : a' + ((b - a').toNat : ℕ) = b := by omega
  have hle : K.IsLE (a' + ((b - a').toNat : ℕ)) := by rw [hd]; infer_instance
  exact WeilConjectures.TraceFormula.Glue.GoodV.of_bounded h0 (b - a').toNat K a' this hle fun i _ _ ↦ hK i

end Ab

end WeilConjectures.TraceFormula.Glue


