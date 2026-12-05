-- Prove2me | solution 1 for WeilConjectures.Homological.pullFactors_inv_shift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:18:57.834211+00:00
-- url     : https://prove2.me/submissions/2120aa5e-ba51-424a-811a-5959c4226499

import Mathlib
import Definitions.hex_1d.hex_11.Def_WeilConjectures_TraceFormula_AdditivityNaturalPull
import Theorems.hex_d2.hex_4a.Thm_WeilConjectures_Homological_mapHomotopyCategoryPlus_commShiftIso_comp
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.pullFactors_inv_shift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus pullFactors Fh)

namespace WeilConjectures.Homological

variable {A C D : Type*} [Category* A] [Category* C] [Category* D] [Abelian A] [Abelian C] [Abelian D]

variable [HasDerivedCategory A] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives A]
  (P : A ⥤ C) (L : C ⥤ D) [P.Additive] [L.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L]

omit [Abelian A] [Abelian C] [Abelian D] [HasDerivedCategory A] [HasDerivedCategory C]
  [HasDerivedCategory D] [EnoughInjectives A] [P.Additive] [L.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L] in
private lemma chainPF {E : Type*} [Category* E] {X₀ X₁ X₂ X₃ X₄ Y₁ Y₂ W : E} (a : X₀ ⟶ X₁)
    (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄) (x : X₀ ⟶ Y₁) (a' : Y₁ ⟶ X₂) (y : Y₁ ⟶ Y₂)
    (q₁ : Y₂ ⟶ W) (q₂ : W ⟶ X₄) (z : X₀ ⟶ Y₂) (n : x ≫ a' = a ≫ b)
    (s : y ≫ q₁ ≫ q₂ = a' ≫ c ≫ d) (h3 : x ≫ y = z) :
    a ≫ b ≫ c ≫ d = z ≫ q₁ ≫ q₂ := by
  rw [← reassoc_of% n, ← s, ← reassoc_of% h3]

omit [HasDerivedCategory A] [EnoughInjectives A] in

/-- The factorization of $L^+$ through $K^+$ commutes with shifts -/
theorem _root_.solution (K : HomotopyCategory.Plus A) :
    (pullFactors L).inv.app (P.mapHomotopyCategoryPlus.obj (K⟦(1 : ℤ)⟧)) ≫
        (pullPlus L).map (((Fh P).commShiftIso (1 : ℤ)).hom.app K) ≫
        ((pullPlus L).commShiftIso (1 : ℤ)).hom.app
          (DerivedCategory.Plus.Qh.obj (P.mapHomotopyCategoryPlus.obj K)) =
      ((Fh (P ⋙ L)).commShiftIso (1 : ℤ)).hom.app K ≫
        ((pullFactors L).inv.app (P.mapHomotopyCategoryPlus.obj K))⟦(1 : ℤ)⟧' := by
  have n := (pullFactors L).inv.naturality
    ((P.mapHomotopyCategoryPlus.commShiftIso (1 : ℤ)).hom.app K)
  have s := NatTrans.shift_app_comm (pullFactors L).inv (1 : ℤ) (P.mapHomotopyCategoryPlus.obj K)
  simp only [Functor.comp_map, Functor.commShiftIso_comp_hom_app, Category.assoc] at n s
  simp only [Fh, Functor.commShiftIso_comp_hom_app, Functor.map_comp, Category.assoc]
  have h3 := congrArg DerivedCategory.Plus.Qh.map (mapHomotopyCategoryPlus_commShiftIso_comp P L 1 K)
  rw [DerivedCategory.Plus.Qh.map_comp] at h3
  exact chainPF _ _ _ _ _ _ _ _ _ _ n s h3

end WeilConjectures.Homological
end

end
