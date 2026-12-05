-- Prove2me | Definitions.hex_63.hex_ea.Def_WeilConjectures_TraceFormula_ProjDevissageGEHeavy
-- name    : WeilConjectures_TraceFormula_ProjDevissageGEHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:03:00.005126+00:00
-- url     : https://prove2.me/theorems/63ea75a0-8d54-571e-94eb-02927458e05b
-- title:
--   Bijectivity along a distinguished triangle
-- statement:
--   For a distinguished triangle $S$ and an object $W$, the map induced by $\Phi$ on morphisms from $W$ into $S_2$ is bijective when it is bijective for $S_1$, $S_3$ and suitably surjective or injective for their shifts (`bijective_mapHom_of_distTriang`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Theorems.hex_e9.hex_25.Thm_WeilConjectures_TraceFormula_Proj_five_bijective
import Definitions.hex_47.hex_16.Def_WeilConjectures_TraceFormula_ProjDevissageGE

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Bijectivity along a distinguished triangle -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace WeilConjectures.TraceFormula.Proj

section Pointwise

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasZeroObject 𝒞] [HasZeroObject 𝒟]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [Preadditive 𝒞] [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
  [Pretriangulated 𝒞] [Pretriangulated 𝒟]
  (Φ : 𝒞 ⥤ 𝒟) [Φ.CommShift ℤ] [Φ.IsTriangulated]

theorem bijective_mapHom_of_distTriang (S : Triangle 𝒞) (hS : S ∈ distTriang 𝒞) (W : 𝒞)
    (s₁ : Function.Surjective (mapHom Φ W (S.obj₃⟦(-1 : ℤ)⟧)))
    (b₂ : Function.Bijective (mapHom Φ W S.obj₁)) (b₄ : Function.Bijective (mapHom Φ W S.obj₃))
    (i₅ : Function.Injective (mapHom Φ W (S.obj₁⟦(1 : ℤ)⟧))) :
    Function.Bijective (mapHom Φ W S.obj₂) := by
  have hR : S.invRotate ∈ distTriang 𝒞 := inv_rot_of_distTriang S hS
  have hΦS := Φ.map_distinguished S hS
  have hΦR := Φ.map_distinguished S.invRotate hR
  refine five_bijective (Preadditive.rightComp W S.invRotate.mor₁)
    (Preadditive.rightComp W S.mor₁) (Preadditive.rightComp W S.mor₂)
    (Preadditive.rightComp W S.mor₃)
    (Preadditive.rightComp (Φ.obj W) (Φ.map S.invRotate.mor₁))
    (Preadditive.rightComp (Φ.obj W) (Φ.map S.mor₁))
    (Preadditive.rightComp (Φ.obj W) (Φ.map S.mor₂))
    (Preadditive.rightComp (Φ.obj W) (Φ.map S.mor₃))
    (mapHom Φ W _) (mapHom Φ W _) (mapHom Φ W _) (mapHom Φ W _) (mapHom Φ W _)
    (fun a ↦ Φ.map_comp _ _) (fun a ↦ Φ.map_comp _ _) (fun a ↦ Φ.map_comp _ _)
    (fun a ↦ Φ.map_comp _ _)
    (fun a ha ↦ (Triangle.coyoneda_exact₂ S.invRotate hR a ha).imp fun b hb ↦ hb.symm)
    (fun a ha ↦ (Triangle.coyoneda_exact₂ S hS a ha).imp fun b hb ↦ hb.symm)
    (fun a ha ↦ (Triangle.coyoneda_exact₃ S hS a ha).imp fun b hb ↦ hb.symm)
    (fun a ↦ by
      exact (Category.assoc _ _ _).trans
        ((congrArg (a ≫ ·) (comp_distTriang_mor_zero₁₂ _ hR)).trans comp_zero))
    (fun a ↦ by
      exact (Category.assoc _ _ _).trans
        ((congrArg (a ≫ ·) (comp_distTriang_mor_zero₁₂ _ hS)).trans comp_zero))
    (fun b hb ↦ (Triangle.coyoneda_exact₂ _ hΦR b hb).imp fun c hc ↦ hc.symm)
    (fun b hb ↦ (Triangle.coyoneda_exact₂ _ hΦS b hb).imp fun c hc ↦ hc.symm)
    (fun b hb ↦ by
      have hb' : b ≫ Φ.map S.mor₃ = 0 := hb
      have : b ≫ (Φ.mapTriangle.obj S).mor₃ = 0 := by
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) hb').trans zero_comp)
      exact (Triangle.coyoneda_exact₃ _ hΦS b this).imp fun c hc ↦ hc.symm)
    (fun b ↦ by
      exact (Category.assoc _ _ _).trans ((congrArg (b ≫ ·)
        ((Φ.map_comp _ _).symm.trans ((congrArg Φ.map (comp_distTriang_mor_zero₁₂ _ hS)).trans
          (Φ.map_zero _ _)))).trans comp_zero))
    (fun b ↦ by
      exact (Category.assoc _ _ _).trans ((congrArg (b ≫ ·)
        ((Φ.map_comp _ _).symm.trans ((congrArg Φ.map (comp_distTriang_mor_zero₂₃ _ hS)).trans
          (Φ.map_zero _ _)))).trans comp_zero))
    s₁ b₂ b₄ i₅

end Pointwise

section BoundedBelow

open DerivedCategory

variable {𝒜 ℬ : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜] [Category* ℬ] [Abelian ℬ]
  [HasDerivedCategory ℬ] (Φ : DerivedCategory 𝒜 ⥤ DerivedCategory ℬ) [Φ.CommShift ℤ]
  [Φ.IsTriangulated] (V : DerivedCategory 𝒜) (P : 𝒜 → Prop)

end BoundedBelow

end WeilConjectures.TraceFormula.Proj


