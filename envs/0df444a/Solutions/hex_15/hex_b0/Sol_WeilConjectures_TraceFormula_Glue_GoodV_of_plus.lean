-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.GoodV.of_plus
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:12:08.992153+00:00
-- url     : https://prove2.me/submissions/55d3bf28-868c-44f3-ae5a-a9ace0da3f08

import Mathlib
import Definitions.hex_c6.hex_5f.Def_WeilConjectures_TraceFormula_GlueFibrationRfVanishHeavy1
import Theorems.hex_b1.hex_11.Thm_WeilConjectures_TraceFormula_Glue_isGE_rightDerivedPlus

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Glue.GoodV.of_plus`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.TraceFormula.Glue.sheafFiber_additive_RfV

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

open GoodV in

/-- Vanishing over a closed subset for bounded-below complexes -/
theorem _root_.solution (h0 : ∀ G, VanishOver g iZ G →
      GoodV g iZ ((DerivedCategory.Plus.singleFunctor _ 0).obj G))
    (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hK : ∀ i, VanishOver g iZ ((DerivedCategory.Plus.homologyFunctor _ i).obj K)) :
    GoodV g iZ K := by
  intro q Ω _ _ z
  let t := DerivedCategory.Plus.TStructure.t (C := SmallEtaleAbelianSheaf X)
  let T := (t.triangleLEGE q (q + 1) rfl).obj K
  have hT : T ∈ distTriang _ := t.triangleLEGE_distinguished q (q + 1) rfl K
  let T₀ := DerivedCategory.Plus.ι.mapTriangle.obj T
  have hT₀ : T₀ ∈ distTriang _ := DerivedCategory.Plus.ι.map_distinguished T hT
  have i₃ : T.obj₃.IsGE (q + 1) := by
    show t.IsGE ((t.truncGE (q + 1)).obj K) (q + 1)
    infer_instance
  have i₁ : T.obj₁.IsLE q := by
    show t.IsLE ((t.truncLE q).obj K) q
    infer_instance
  have hz₃ : ∀ i, i < q + 1 → IsZero ((DerivedCategory.homologyFunctor _ i).obj T₀.obj₃) :=
    fun i hi ↦ DerivedCategory.isZero_of_isGE (DerivedCategory.Plus.ι.obj T.obj₃) (q + 1) i hi
  have hz₁ : ∀ i, q < i → IsZero ((DerivedCategory.homologyFunctor _ i).obj T₀.obj₁) :=
    fun i hi ↦ DerivedCategory.isZero_of_isLE (DerivedCategory.Plus.ι.obj T.obj₁) q i hi

  have hA : GoodV g iZ T.obj₁ := by
    refine GoodV.of_isLE h0 T.obj₁ q fun i ↦ ?_
    rcases le_or_gt i q with hi | hi
    · have hm : Mono ((DerivedCategory.homologyFunctor _ i).map T₀.mor₁) :=
        (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T₀ hT₀ (i - 1) i
          (by omega)).2 ((hz₃ (i - 1) (by omega)).eq_of_src _ _)
      have he : Epi ((DerivedCategory.homologyFunctor _ i).map T₀.mor₁) :=
        (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T₀ hT₀ i).2
          ((hz₃ i (by omega)).eq_of_tgt _ _)
      have : IsIso ((DerivedCategory.homologyFunctor _ i).map T₀.mor₁) := isIso_of_mono_of_epi _
      exact VanishOver.of_iso (asIso ((DerivedCategory.homologyFunctor _ i).map T₀.mor₁)).symm (hK i)
    · exact VanishOver.of_isZero (hz₁ i hi)

  have hC : IsZero ((DerivedCategory.Plus.homologyFunctor _ q).obj
      ((Proj.derivedPush g).obj T.obj₃)) := by
    have := isGE_rightDerivedPlus (smallEtalePushforward g) T.obj₃ (q + 1)
    exact DerivedCategory.isZero_of_isGE
      (DerivedCategory.Plus.ι.obj ((Proj.derivedPush g).obj T.obj₃)) (q + 1) q (by omega)
  let T' := (Additivity.rfMapTriangle (smallEtalePushforward g)).obj T
  have hT' : T' ∈ distTriang _ :=
    Additivity.rfMapTriangle_distinguished (smallEtalePushforward g) T hT
  let H := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf Y) 0
  exact ((H.homologySequence_exact₂ T' hT' q).map
    (Scheme.pointSmallEtale (z ≫ iZ)).sheafFiber).isZero_X₂
      ((hA q Ω z).eq_of_src _ _)
      ((Functor.map_isZero ((Scheme.pointSmallEtale (z ≫ iZ)).sheafFiber (A := Ab.{1})) hC).eq_of_tgt _ _)

end Ab

end WeilConjectures.TraceFormula.Glue
end

end
