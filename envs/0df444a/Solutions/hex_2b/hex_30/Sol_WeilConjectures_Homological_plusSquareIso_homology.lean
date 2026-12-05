-- Prove2me | solution 1 for WeilConjectures.Homological.plusSquareIso_homology
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:12:04.426045+00:00
-- url     : https://prove2.me/submissions/eb3faf3c-f5b2-47fb-9cf3-dbb6d974cf9e

import Mathlib
import Theorems.hex_7b.hex_6d.Thm_WeilConjectures_Homological_derivedHomology_square
import Theorems.hex_c5.hex_85.Thm_WeilConjectures_Homological_exactPlusHomologyNatIso_hom_app
import Theorems.hex_bd.hex_48.Thm_WeilConjectures_Homological_plusSquareIso_hom_iota

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.plusSquareIso_homology`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits


open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso)

namespace WeilConjectures.Homological

section ShortComplexComp

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

end ShortComplexComp

section Cochain

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]


end Cochain

section Derived

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]


end Derived

section DerivedFun

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]


end DerivedFun

section Carre

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {F₁ : A ⥤ B} {F₂ : B ⥤ D} {F₃ : A ⥤ C} {F₄ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive] [F₄.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄]


end Carre

section CarreSingle

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {F₁ : A ⥤ B} {F₂ : B ⥤ D} {F₃ : A ⥤ C} {F₄ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive] [F₄.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄]


/-- Cohomology of a square of exact functors on $D^+$ -/
theorem _root_.solution (α : F₁ ⋙ F₂ ≅ F₃ ⋙ F₄) (i : ℤ) (M : DerivedCategory.Plus A) :
    (DerivedCategory.Plus.homologyFunctor D i).map ((plusSquareIso α).hom.app M) ≫
        (exactPlusHomologyNatIso F₄ i).hom.app ((pullPlus F₃).obj M) ≫
        F₄.map ((exactPlusHomologyNatIso F₃ i).hom.app M) =
      (exactPlusHomologyNatIso F₂ i).hom.app ((pullPlus F₁).obj M) ≫
        F₂.map ((exactPlusHomologyNatIso F₁ i).hom.app M) ≫
        α.hom.app ((DerivedCategory.Plus.homologyFunctor A i).obj M) := by
  rw [exactPlusHomologyNatIso_hom_app, exactPlusHomologyNatIso_hom_app,
    exactPlusHomologyNatIso_hom_app, exactPlusHomologyNatIso_hom_app]
  have h := derivedHomology_square α i (DerivedCategory.Plus.ι.obj M)
  rw [← WeilConjectures.Homological.plusSquareIso_hom_iota] at h
  exact h

end CarreSingle

end WeilConjectures.Homological
end

end
