-- Prove2me | solution 1 for WeilConjectures.Etale.finiteChart_modelTrace_corner_const
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T08:01:00.914844+00:00
-- url     : https://prove2.me/submissions/4807b947-65a2-4ff8-b9d1-45782a44c188

import Mathlib
import Definitions.hex_27.hex_45.Def_WeilConjectures_Etale_O4e8shEqHeavy3
import Theorems.hex_16.hex_5e.Thm_WeilConjectures_Etale_finiteChartCorner_literal_comparison
import Theorems.hex_ec.hex_78.Thm_WeilConjectures_Etale_finiteChart_modelTrace_corner_literal

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finiteChart_modelTrace_corner_const`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.Etale.TorsionColim
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

private theorem kc_abs {V C' C P' P S : Type*} [Category V] [Category C'] [Category C] [Category P']
    [Category P] [Category S]
    (L : ℕ ⥤ V) (cs' : V ⥤ C') (cs : V ⥤ C) (j'! : C' ⥤ P') (j! : C ⥤ P) (Fm : C' ⥤ C)
    (R' : P' ⥤ S) (R : P ⥤ S) (E : S ⥤ V) (H' : P' ⥤ V) (H : P ⥤ V)
    (coh' : H' ≅ R' ⋙ E) (coh : H ≅ R ⋙ E)
    (cor : (L ⋙ cs') ⋙ j'! ⋙ R' ≅ (L ⋙ cs') ⋙ Fm ⋙ j! ⋙ R) (q : cs' ⋙ Fm ⟶ cs)
    (T : (L ⋙ cs) ⋙ j! ⋙ H ⟶ L) (T' : (L ⋙ cs') ⋙ j'! ⋙ H' ⟶ L)
    (hkb : KcNatHyp L cs' cs j'! j! Fm R' R E H' H coh' coh cor q T T')
    (ν : ℕ)
    (κ : E.obj (((L ⋙ cs') ⋙ j'! ⋙ R').obj ν) ⟶ E.obj (((L ⋙ cs') ⋙ Fm ⋙ j! ⋙ R).obj ν))
    (hκ : KcCornerHyp L cs' j'! Fm j! R' R E cor ν κ)
    (Tc : H.obj (j!.obj (cs.obj (L.obj ν))) ⟶ L.obj ν) (hTc : Tc = T.app ν)
    (Tc' : H'.obj (j'!.obj (cs'.obj (L.obj ν))) ⟶ L.obj ν) (hTc' : Tc' = T'.app ν) :
    coh'.hom.app (j'!.obj (cs'.obj (L.obj ν))) ≫ κ ≫ coh.inv.app (j!.obj (Fm.obj (cs'.obj (L.obj ν)))) ≫
      H.map (j!.map (q.app (L.obj ν))) ≫ Tc = Tc' := by
  unfold KcCornerHyp at hκ
  unfold KcNatHyp at hkb
  obtain rfl := eq_of_heq hκ
  subst hTc hTc'
  have h := congrArg (fun φ => NatTrans.app φ ν) hkb
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency.types false in

/-- Model traces through the finite chart corner, literal models -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X W W' : Scheme.{0}} (g : X ⟶ Spec (.of K)) [IsProper g]
    (hproj : LocallyProjective K g) (d : ℕ) (ι : W ⟶ X) [IsOpenImmersion ι] (ι' : W' ⟶ X) [IsOpenImmersion ι']
    (b : W' ⟶ W) [IsFinite b] [Flat b] [LocallyOfFinitePresentation b]
    [TopologicalSpace.NoetherianSpace W] [TopologicalSpace.NoetherianSpace W'] (hbproj : LocallyProjective K b)
    (u : W ⟶ Spec (.of (MvPolynomial (Fin d) K))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = ι ≫ g)
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (a' : Model (b ≫ u)) [IsFinite a'.p] (ha' : LocallyProjective K a'.p)
    (hdf : ∀ s : Spec (.of K), topologicalKrullDim ↥((ι ≫ g).base ⁻¹' {s}) ≤ d)
    (hfac : (𝟙 W' ≫ ι') ≫ g = ((𝟙 W' ≫ b) ≫ ι) ≫ g) (fac'' : (𝟙 W' ≫ ι') ≫ g = (𝟙 W' ≫ b) ≫ ι ≫ g)
    (afac : a'.j ≫ a'.p = (𝟙 W' ≫ b) ≫ u)
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K K)))]
    (hS : IsUnit (ℓ : Γ(Spec (.of K), ⊤))) (ν : ℕ) :
    haveI : ∀ x, ((lerayShriekAb (𝟙 W') b).obj ((CurveTr.Dsh ℓ W' ⋙ DerivedCategory.Plus.singleFunctor _ 0).obj x)).IsLE
        ((2 * 0 : ℕ) : ℤ) := fun x => finiteFirst_isLE_first ℓ (𝟙 W') b x
    haveI : IsFinite (openFiniteModel (𝟙 W') b).p := (inferInstance : IsFinite b)
    haveI : LocallyQuasiFinite (𝟙 W' ≫ b) := inferInstance
    (cohomologyAsHigherSectionsNatIso g (2 * d)).hom.app ((shriek (𝟙 W' ≫ ι')).obj ((constantSheaf (smallEtaleSiteTopology W') Ab.{1}).obj ((CurveTr.Lseq ℓ).obj ν))) ≫
      ((terminalEvaluation (Spec (.of K))).map ((lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K K))) (𝟙 W' ≫ ι') g ι g (𝟙 W') b hproj hproj
          hbproj hfac d 0 ℓ hdf hS (CurveTr.Dsh ℓ W') (constantLevelComplex_isLevel ℓ W')
          (fun x y => constantLevelShriek_isPrimary ℓ (𝟙 W') b x y)).hom.app ν)) ≫
      (cohomologyAsHigherSectionsNatIso g (2 * d)).inv.app ((shriek ι).obj ((RfShriek.higher (𝟙 W') b 0).obj ((constantSheaf (smallEtaleSiteTopology W') Ab.{1}).obj ((CurveTr.Lseq ℓ).obj ν)))) ≫
      (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map ((shriek ι).map ((qfTraceConst (openFiniteModel (𝟙 W') b)).app ((CurveTr.Lseq ℓ).obj ν))) ≫
      (o4e8mtl ℓ hℓ d ({ P := X, j := ι, p := g, fac := rfl } : Model (ι ≫ g)) hproj u hu a ha ν) =
    (o4e8mtl ℓ hℓ d ({ P := X, j := 𝟙 W' ≫ ι', p := g, fac := fac'' } : Model ((𝟙 W' ≫ b) ≫ ι ≫ g)) hproj ((𝟙 W' ≫ b) ≫ u) (by rw [Category.assoc, hu])
      ({ P := a'.P, j := a'.j, p := a'.p, fac := afac } : Model ((𝟙 W' ≫ b) ≫ u)) ha' ν) := by
  haveI : ∀ x, ((lerayShriekAb (𝟙 W') b).obj ((CurveTr.Dsh ℓ W' ⋙ DerivedCategory.Plus.singleFunctor _ 0).obj x)).IsLE
      ((2 * 0 : ℕ) : ℤ) := fun x => finiteFirst_isLE_first ℓ (𝟙 W') b x
  haveI : IsFinite (openFiniteModel (𝟙 W') b).p := (inferInstance : IsFinite b)
  haveI : LocallyQuasiFinite (𝟙 W' ≫ b) := inferInstance
  have hk := (kc_abs (CurveTr.Lseq ℓ) (constantSheaf (smallEtaleSiteTopology W') Ab.{1})
    (constantSheaf (smallEtaleSiteTopology W) Ab.{1}) (shriek (𝟙 W' ≫ ι')) (shriek ι) (RfShriek.higher (𝟙 W') b 0)
    (higherDirectImage g (2 * d)) (higherDirectImage g (2 * d)) (terminalEvaluation (Spec (.of K)))
    (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)) (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d))
    (cohomologyAsHigherSectionsNatIso g (2 * d)) (cohomologyAsHigherSectionsNatIso g (2 * d))
    (finiteChartCorner ℓ hℓ K d (𝟙 W' ≫ b) (openFiniteModel (𝟙 W') b) hbproj ({ P := X, j := ι, p := g, fac := rfl } : Model (ι ≫ g)) hproj hdf rfl
        ({ P := X, j := 𝟙 W' ≫ ι', p := g, fac := fac'' } : Model ((𝟙 W' ≫ b) ≫ ι ≫ g)) hproj)
    (qfTraceConst (openFiniteModel (𝟙 W') b))
    (modelTraceLevels ℓ hℓ d ({ P := X, j := ι, p := g, fac := rfl } : Model (ι ≫ g)) hproj u hu a ha)
    (modelTraceLevels ℓ hℓ d ({ P := X, j := 𝟙 W' ≫ ι', p := g, fac := fac'' } : Model ((𝟙 W' ≫ b) ≫ ι ≫ g)) hproj ((𝟙 W' ≫ b) ≫ u)
        (by rw [Category.assoc, hu]) ({ P := a'.P, j := a'.j, p := a'.p, fac := afac } : Model ((𝟙 W' ≫ b) ≫ u)) ha')
    (finiteChart_modelTrace_corner_literal ℓ hℓ g hproj d ι ι' b hbproj u hu a ha a' ha' hdf fac'' afac)
    ν
    ((terminalEvaluation (Spec (.of K))).map ((lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K K))) (𝟙 W' ≫ ι') g ι g (𝟙 W') b hproj hproj
          hbproj hfac d 0 ℓ hdf hS (CurveTr.Dsh ℓ W') (constantLevelComplex_isLevel ℓ W')
          (fun x y => constantLevelShriek_isPrimary ℓ (𝟙 W') b x y)).hom.app ν))
    (finiteChartCorner_literal_comparison ℓ hℓ g hproj d ι ι' b hbproj hdf hfac fac'' hS ν)
    (o4e8mtl ℓ hℓ d ({ P := X, j := ι, p := g, fac := rfl } : Model (ι ≫ g)) hproj u hu a ha ν) ((by have hk := (Eq.refl (o4e8mtl ℓ hℓ d ({ P := X, j := ι, p := g, fac := rfl } : Model (ι ≫ g)) hproj u hu a ha ν)); exact hk))
    (o4e8mtl ℓ hℓ d ({ P := X, j := 𝟙 W' ≫ ι', p := g, fac := fac'' } : Model ((𝟙 W' ≫ b) ≫ ι ≫ g)) hproj ((𝟙 W' ≫ b) ≫ u) (by rw [Category.assoc, hu])
      ({ P := a'.P, j := a'.j, p := a'.p, fac := afac } : Model ((𝟙 W' ≫ b) ≫ u)) ha' ν)
    ((by
      have hk := (Eq.refl (o4e8mtl ℓ hℓ d ({ P := X, j := 𝟙 W' ≫ ι', p := g, fac := fac'' } : Model ((𝟙 W' ≫ b) ≫ ι ≫ g)) hproj ((𝟙 W' ≫ b) ≫ u) (by rw [Category.assoc, hu])
      ({ P := a'.P, j := a'.j, p := a'.p, fac := afac } : Model ((𝟙 W' ≫ b) ≫ u)) ha' ν))
      exact hk)))
  exact hk

end WeilConjectures.Etale
end

end
