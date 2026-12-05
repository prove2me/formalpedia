-- Prove2me | solution 1 for WeilConjectures.Homological.baseChange_shriekHigher_of_homology_single
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:33:56.294458+00:00
-- url     : https://prove2.me/submissions/720319ed-bde3-4d54-b6cc-f9202abf63be

import Mathlib
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat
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
# Solution of `WeilConjectures.Homological.baseChange_shriekHigher_of_homology_single`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso exactPlusHomologyNatIso)

namespace WeilConjectures.Homological

section Abstrait

variable {A B C C' D D' : Type*} [Category* A] [Category* B] [Category* C] [Category* C']
  [Category* D] [Category* D'] [Abelian A] [Abelian B] [Abelian C] [Abelian C'] [Abelian D]
  [Abelian D'] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [HasDerivedCategory C'] [HasDerivedCategory D] [HasDerivedCategory D']
  [EnoughInjectives C] [EnoughInjectives C']
  (J : A ⥤ C) (J' : B ⥤ C') (Uf : A ⥤ B) (I : C ⥤ C') (P : C ⥤ D) (P' : C' ⥤ D') (V : D ⥤ D')
  [J.Additive] [J'.Additive] [I.Additive] [P.Additive] [P'.Additive] [V.Additive]
  [PreservesFiniteLimits J] [PreservesFiniteColimits J]
  [PreservesFiniteLimits J'] [PreservesFiniteColimits J']
  [PreservesFiniteLimits I] [PreservesFiniteColimits I]
  [PreservesFiniteLimits V] [PreservesFiniteColimits V]

/-- Abstract form of the cohomological reading of a derived base change map -/
theorem _root_.solution
    (bc : P.rightDerivedFunctorPlus ⋙ pullPlus V ⟶ pullPlus I ⋙ P'.rightDerivedFunctorPlus)
    {Hq : C ⥤ D} {Hq' : C' ⥤ D'} (q : ℕ)
    (ρ : DerivedCategory.Plus.singleFunctor C 0 ⋙ P.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor D (q : ℤ) ≅ Hq)
    (ρ' : DerivedCategory.Plus.singleFunctor C' 0 ⋙ P'.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor D' (q : ℤ) ≅ Hq')
    (b : Hq ⋙ V ⟶ I ⋙ Hq')
    (hb : ∀ G : C, (exactPlusHomologyNatIso V q).inv.app
          (P.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj G)) ≫
        (DerivedCategory.Plus.homologyFunctor D' q).map
          (bc.app ((DerivedCategory.Plus.singleFunctor C 0).obj G) ≫
            P'.rightDerivedFunctorPlus.map ((exactPlusSingleNatIso I 0).hom.app G)) ≫
          ρ'.hom.app (I.obj G) =
        V.map (ρ.hom.app G) ≫ b.app G)
    (κ : J ⋙ I ≅ Uf ⋙ J') (F : A) :
    V.map ((DerivedCategory.Plus.homologyFunctor D q).map (P.rightDerivedFunctorPlus.map
          ((exactPlusSingleNatIso J 0).hom.app F)) ≫ ρ.hom.app (J.obj F)) ≫
        b.app (J.obj F) ≫ Hq'.map (κ.hom.app F) =
      (exactPlusHomologyNatIso V q).inv.app
          (P.rightDerivedFunctorPlus.obj ((pullPlus J).obj
            ((DerivedCategory.Plus.singleFunctor A 0).obj F))) ≫
        (DerivedCategory.Plus.homologyFunctor D' q).map
          (bc.app ((pullPlus J).obj ((DerivedCategory.Plus.singleFunctor A 0).obj F)) ≫
            P'.rightDerivedFunctorPlus.map
              ((pullPlus I).map ((exactPlusSingleNatIso J 0).hom.app F) ≫
                (exactPlusSingleNatIso I 0).hom.app (J.obj F) ≫
                  (DerivedCategory.Plus.singleFunctor C' 0).map (κ.hom.app F) ≫
                    (exactPlusSingleNatIso J' 0).inv.app (Uf.obj F))) ≫
          (DerivedCategory.Plus.homologyFunctor D' q).map (P'.rightDerivedFunctorPlus.map
            ((exactPlusSingleNatIso J' 0).hom.app (Uf.obj F))) ≫
            ρ'.hom.app (J'.obj (Uf.obj F)) := by
  have hρ' := ρ'.hom.naturality (κ.hom.app F)
  have hE := (exactPlusHomologyNatIso V q).inv.naturality
    (P.rightDerivedFunctorPlus.map ((exactPlusSingleNatIso J 0).hom.app F))
  have hc := bc.naturality ((exactPlusSingleNatIso J 0).hom.app F)
  simp only [Functor.comp_map, Functor.comp_obj] at hρ' hE hc
  have hcH : (DerivedCategory.Plus.homologyFunctor D' q).map
        ((pullPlus V).map (P.rightDerivedFunctorPlus.map ((exactPlusSingleNatIso J 0).hom.app F))) ≫
      (DerivedCategory.Plus.homologyFunctor D' q).map
        (bc.app ((DerivedCategory.Plus.singleFunctor C 0).obj (J.obj F))) =
      (DerivedCategory.Plus.homologyFunctor D' q).map
          (bc.app ((pullPlus J).obj ((DerivedCategory.Plus.singleFunctor A 0).obj F))) ≫
        (DerivedCategory.Plus.homologyFunctor D' q).map (P'.rightDerivedFunctorPlus.map
          ((pullPlus I).map ((exactPlusSingleNatIso J 0).hom.app F))) := by
    rw [← Functor.map_comp, hc, Functor.map_comp]
  have hcancel : (DerivedCategory.Plus.homologyFunctor D' q).map (P'.rightDerivedFunctorPlus.map
        ((exactPlusSingleNatIso J' 0).inv.app (Uf.obj F))) ≫
      (DerivedCategory.Plus.homologyFunctor D' q).map (P'.rightDerivedFunctorPlus.map
        ((exactPlusSingleNatIso J' 0).hom.app (Uf.obj F))) = 𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  rw [Functor.map_comp, Category.assoc, ← reassoc_of% (hb (J.obj F)), ← hρ', reassoc_of% hE]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hcH, reassoc_of% hcancel]

end Abstrait

end WeilConjectures.Homological

namespace WeilConjectures.Etale

open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.Homological

variable {U P Y U' P' Y' : Scheme.{0}}
  (j : U ⟶ P)
  (j' : U' ⟶ P')
  [IsOpenImmersion j]
  [IsOpenImmersion j']

end WeilConjectures.Etale
end

end
