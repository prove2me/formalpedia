-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.PhiGood.of_isGE
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:31.549314+00:00
-- url     : https://prove2.me/submissions/ff6d0795-c8f3-4fc0-963a-315465076659

import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Definitions.hex_63.hex_ea.Def_WeilConjectures_TraceFormula_ProjDevissageGEHeavy
import Theorems.hex_d0.hex_c7.Thm_WeilConjectures_TraceFormula_Proj_bijective_mapHom_of_isLE_isGE
import Theorems.hex_58.hex_fe.Thm_WeilConjectures_TraceFormula_Proj_PhiGood_of_bounded

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.PhiGood.of_isGE`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace WeilConjectures.TraceFormula.Proj

section Pointwise

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasZeroObject 𝒞] [HasZeroObject 𝒟]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [Preadditive 𝒞] [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
  [Pretriangulated 𝒞] [Pretriangulated 𝒟]
  (Φ : 𝒞 ⥤ 𝒟) [Φ.CommShift ℤ] [Φ.IsTriangulated]

end Pointwise

section BoundedBelow

open DerivedCategory

variable {𝒜 ℬ : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜] [Category* ℬ] [Abelian ℬ]
  [HasDerivedCategory ℬ] (Φ : DerivedCategory 𝒜 ⥤ DerivedCategory ℬ) [Φ.CommShift ℤ]
  [Φ.IsTriangulated] (V : DerivedCategory 𝒜) (P : 𝒜 → Prop)

/-- A good property on bounded-below complexes -/
theorem _root_.solution (hPi : ∀ {A B : 𝒜}, (A ≅ B) → P A → P B)
    (hP : ∀ (A : 𝒜) (n : ℤ), P A → ΦGood Φ V ((singleFunctor 𝒜 n).obj A))
    (hΦ : ∀ (X : DerivedCategory 𝒜) (b : ℤ), X.IsGE b → (Φ.obj X).IsGE b)
    [V.IsLE 0] (hV : (Φ.obj V).IsLE 0) (X : DerivedCategory 𝒜) (a : ℤ) [X.IsGE a]
    (hX : ∀ i, P ((homologyFunctor 𝒜 i).obj X)) : ΦGood Φ V X := by
  intro n k
  let m := max a (k - n)
  let T := ((TStructure.t (C := 𝒜)).triangleLEGE m (m + 1) rfl).obj X
  have hT : T ∈ distTriang _ :=
    (TStructure.t (C := 𝒜)).triangleLEGE_distinguished m (m + 1) rfl X
  have h₃ : T.obj₃.IsGE (m + 1) := by
    show (TStructure.t (C := 𝒜)).IsGE ((TStructure.t.truncGE (m + 1)).obj X) (m + 1)
    infer_instance
  have hz₃ : ∀ i, i < m + 1 → IsZero ((homologyFunctor 𝒜 i).obj T.obj₃) := fun i hi ↦
    DerivedCategory.isZero_of_isGE T.obj₃ (m + 1) i hi

  have g₁ : ΦGood Φ V T.obj₁ := by
    have : T.obj₁.IsGE a := by
      show (TStructure.t (C := 𝒜)).IsGE ((TStructure.t.truncLE m).obj X) a
      infer_instance
    have hle : T.obj₁.IsLE (a + ((m - a).toNat : ℕ)) := by
      have h : a + (((m - a).toNat : ℕ) : ℤ) = m := by omega
      rw [h]
      show (TStructure.t (C := 𝒜)).IsLE ((TStructure.t.truncLE m).obj X) m
      infer_instance
    refine WeilConjectures.TraceFormula.Proj.PhiGood.of_bounded Φ V P hPi hP _ T.obj₁ a inferInstance hle fun i _ hi' ↦ ?_
    have hm : Mono ((homologyFunctor 𝒜 i).map T.mor₁) :=
      (HomologySequence.mono_homologyMap_mor₁_iff T hT (i - 1) i (by omega)).2
        ((hz₃ (i - 1) (by omega)).eq_of_src _ _)
    have he : Epi ((homologyFunctor 𝒜 i).map T.mor₁) :=
      (HomologySequence.epi_homologyMap_mor₁_iff T hT i).2 ((hz₃ i (by omega)).eq_of_tgt _ _)
    have : IsIso ((homologyFunctor 𝒜 i).map T.mor₁) := isIso_of_mono_of_epi _
    exact hPi (asIso ((homologyFunctor 𝒜 i).map T.mor₁)).symm (hX i)
  let S := (Triangle.shiftFunctor _ k).obj T
  have hS : S ∈ distTriang _ := Triangle.shift_distinguished T hT k
  have : S.obj₃.IsGE (m + 1 - k) := TStructure.t.isGE_shift T.obj₃ (m + 1) k (m + 1 - k)
  exact bijective_mapHom_of_distTriang Φ S hS (V⟦n⟧)
    (bijective_mapHom_of_isLE_isGE Φ V hΦ hV n (-1) (m + 1 - k) S.obj₃ (by omega)).2
    (g₁ n k) (bijective_mapHom_of_isLE_isGE Φ V hΦ hV n k (m + 1) T.obj₃ (by omega))
    (((g₁.shift k).shift 1).bij n).1

end BoundedBelow

end WeilConjectures.TraceFormula.Proj

end
