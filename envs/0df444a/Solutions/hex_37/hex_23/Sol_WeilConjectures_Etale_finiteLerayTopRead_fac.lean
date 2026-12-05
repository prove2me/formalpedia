-- Prove2me | solution 1 for WeilConjectures.Etale.finiteLerayTopRead_fac
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T02:58:29.806427+00:00
-- url     : https://prove2.me/submissions/0ce0b7c1-5984-407d-a407-6ac54d861a1b

import Mathlib
import Definitions.hex_bb.hex_7d.Def_WeilConjectures_Etale_FiniteLerayTopReadFacDefs
import Definitions.hex_81.hex_f0.Def_WeilConjectures_PoincareDuality_TraceFKLerayTopReadNatHeavy
import Theorems.hex_54.hex_7c.Thm_WeilConjectures_PoincareDuality_TraceFK_constantFiniteLerayInput_isGE
import Theorems.hex_21.hex_1c.Thm_WeilConjectures_PoincareDuality_TraceFK_constantLevelShriek_isPrimary
import Theorems.hex_04.hex_80.Thm_WeilConjectures_PoincareDuality_TraceFK_topTruncationNatIso_zero_fac

attribute [local instance] WeilConjectures.Etale.o4e8s5ShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finiteLerayTopRead_fac`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem o4e8s5_mp_app {C D : Type*} [Category* C] [Category* D] {A B A' B' : C ⥤ D} (α : A ≅ B)
    (e : (A ≅ B) = (A' ≅ B')) (hA : A = A') (hB : B = B') (x : C) :
    (Eq.mp e α).hom.app x = eqToHom (by rw [hA]) ≫ α.hom.app x ≫ eqToHom (by rw [hB]) := by
  subst hA hB
  simp

private theorem o4e8s5_mpr_app {C D : Type*} [Category* C] [Category* D] {A B G : C ⥤ D}
    (e : (A ≅ B) = (G ≅ G)) (hA : A = G) (hB : B = G) (x : C) :
    (Eq.mpr e (Iso.refl G)).hom.app x = eqToHom (by rw [hA]) ≫ eqToHom (by rw [hB]) := by
  subst hA hB
  simp

/-- Removing the truncation at the corner $e=0$ in any degree -/
theorem _root_.solution
    {K : Type} [Field K] [PerfectField K]
    {U M Y Q S : Scheme.{0}}
    (i : U ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsFinite r]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S)
    [IsLocallyNoetherian S] [IsProper q] (hq : LocallyProjective K q)
    (ℓ : ℕ) [Fact ℓ.Prime]
    (d : ℕ) (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (hℓ : IsUnit (ℓ : Γ(S, ⊤))) (ν : ℕ) :
    let E := constantLevelComplex ℓ U ⋙ lerayShriekAb i r
    letI : ∀ ν : ℕ, (E.obj ν).IsLE 0 := constantFiniteShriek_isLE ℓ i r
    let L := E ⋙ pullPlus (shriek k)
    letI : ∀ ν : ℕ, (L.obj ν).IsLE 0 := constantFiniteLerayInput_isLE ℓ i r k
    letI : ∀ ν : ℕ, (L.obj ν).IsGE 0 := constantFiniteLerayInput_isGE ℓ i r k
    let H := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (((0 : ℕ) : ℤ) + 2 * (d : ℤ))
    let SQ := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf Q) 0
    (lerayShriekTopReadNatIso k q hq d ℓ hd hℓ E 0
      (constantLevelShriek_isPrimary ℓ i r)).hom.app ν =
    H.map ((derivedPush q).map
      ((concentratedDiagramIso L 0).hom.app ν ≫
        SQ.map ((exactPlusHomologyNatIso (shriek k) 0).hom.app (E.obj ν)))) ≫
      eqToHom (congrArg (fun n ↦ (DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) n).obj
        ((derivedPush q).obj (SQ.obj ((shriek k).obj
          ((DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf Y) ((0 : ℕ) : ℤ)).obj (E.obj ν))))))
        (by push_cast; ring : ((0 : ℕ) : ℤ) + 2 * (d : ℤ) = 2 * (d : ℤ))) := by
  intro E L H SQ
  let : ∀ ν : ℕ, (E.obj ν).IsLE 0 := constantFiniteShriek_isLE ℓ i r
  let : ∀ ν : ℕ, (L.obj ν).IsLE 0 := constantFiniteLerayInput_isLE ℓ i r k
  let : ∀ ν : ℕ, (L.obj ν).IsGE 0 := constantFiniteLerayInput_isGE ℓ i r k
  let T := DerivedCategory.Plus.TStructure.t (C := SmallEtaleAbelianSheaf Q)
  let π := (T.truncGEπ 0).app (L.obj ν)
  let b := (topTruncationNatIso L 0).hom.app ν
  let c := (exactPlusHomologyNatIso (shriek k) 0).hom.app (E.obj ν)
  have hπ : π ≫ b = (concentratedDiagramIso L 0).hom.app ν :=
    topTruncationNatIso_zero_fac L ν
  simp only [lerayShriekTopReadNatIso, lerayShriekAbCornerNatIso,
    rightDerivedSingleHomologyNatIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.rightUnitor_inv_app,
    asIso_hom, Functor.map_comp,
    Category.id_comp, Category.assoc]
  rw [o4e8s5_mp_app, Nat.recAux_zero, o4e8s5_mpr_app]
  · rw [← hπ]
    simp only [Functor.map_comp, Functor.comp_map, Category.assoc, eqToHom_trans]
    erw [Category.id_comp]
    rfl
  all_goals first | rfl | simp

end WeilConjectures.Etale
end

end
