-- Prove2me | Definitions.hex_6d.hex_46.Def_WeilConjectures_TraceFormula_GlueFibrationRfVanishHeavy2
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfVanishHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:52:59.480687+00:00
-- url     : https://prove2.me/theorems/6d46e89e-4577-5082-9593-2c63ad4e55f1
-- title:
--   Vanishing over a closed subset for sheaves along projective maps
-- statement:
--   For $g$ locally projective over a perfect field and $G$ with `VanishOver`, `GoodV` holds for $G[0]$ (`GoodV.single_zero`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of higher direct images along a proper morphism). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_e6.hex_08.Thm_WeilConjectures_TraceFormula_Glue_isZero_fiber_higherDirectImage

attribute [local instance] WeilConjectures.TraceFormula.Glue.sheafFiber_additive_RfV

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Vanishing over a closed subset for sheaves along projective maps -/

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

theorem GoodV.single_zero {k : Type} [Field k] [PerfectField k] (hg : LocallyProjective k g)
    {G : SmallEtaleAbelianSheaf X} (hG : VanishOver g iZ G) :
    GoodV g iZ ((DerivedCategory.Plus.singleFunctor _ 0).obj G) := by
  have e₀ : Proj.single G ≅ (DerivedCategory.Plus.singleFunctor _ 0).obj G :=
    DerivedCategory.Plus.ι.preimageIso (Proj.plusQIso (DerivedResolution.singlePlus G))
  refine GoodV.of_iso e₀ fun q Ω _ _ z ↦ ?_
  rcases lt_or_ge q 0 with hq | hq
  · exact Functor.map_isZero _ (isZero_homologyDerivedPushSingle_neg g G q hq)
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = (m : ℤ) := ⟨q.toNat, by omega⟩
    exact (WeilConjectures.TraceFormula.Glue.isZero_fiber_higherDirectImage hg hG m z).of_iso
      ((Scheme.pointSmallEtale (z ≫ iZ)).sheafFiber.mapIso (homologyDerivedPushSingleIso g G m))

end Ab

end WeilConjectures.TraceFormula.Glue


