-- Prove2me | solution 1 for WeilConjectures.Etale.finiteChartCorner_literal_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T02:14:16.739206+00:00
-- url     : https://prove2.me/submissions/acc36acc-2754-4d5a-9dc6-3d2feedde3fb

import Mathlib
import Definitions.hex_20.hex_a7.Def_WeilConjectures_Etale_KcNatHyp
import Theorems.hex_52.hex_e3.Thm_WeilConjectures_Etale_br_inst

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finiteChartCorner_literal_comparison`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.Etale.TorsionColim
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem kc_of_heq {V C' C P' P S : Type*} [Category V] [Category C'] [Category C] [Category P']
    [Category P] [Category S]
    (L : ℕ ⥤ V) (cs' : V ⥤ C') (j'! : C' ⥤ P') (Fm : C' ⥤ C) (j! : C ⥤ P)
    (R' : P' ⥤ S) (R : P ⥤ S) (E : S ⥤ V)
    (cor : (L ⋙ cs') ⋙ j'! ⋙ R' ≅ (L ⋙ cs') ⋙ Fm ⋙ j! ⋙ R) (ν : ℕ)
    (κ : E.obj (((L ⋙ cs') ⋙ j'! ⋙ R').obj ν) ⟶ E.obj (((L ⋙ cs') ⋙ Fm ⋙ j! ⋙ R).obj ν))
    {Fa Ga : ℕ ⥤ S} (cor' : Fa ≅ Ga) (hF : (L ⋙ cs') ⋙ j'! ⋙ R' = Fa) (hG : (L ⋙ cs') ⋙ Fm ⋙ j! ⋙ R = Ga)
    (hc : HEq cor cor') (h : HEq κ (E.map (cor'.hom.app ν))) :
    KcCornerHyp L cs' j'! Fm j! R' R E cor ν κ := by
  subst hF hG
  cases eq_of_heq hc
  exact h

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency.types false in

/-- Comparison of the finite chart corner with the Leray corner on literal models -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X W W' : Scheme.{0}} (g : X ⟶ Spec (.of K)) [IsProper g]
    (hproj : LocallyProjective K g) (d : ℕ) (ι : W ⟶ X) [IsOpenImmersion ι] (ι' : W' ⟶ X) [IsOpenImmersion ι']
    (b : W' ⟶ W) [IsFinite b] [Flat b] [LocallyOfFinitePresentation b]
    [TopologicalSpace.NoetherianSpace W] [TopologicalSpace.NoetherianSpace W'] (hbproj : LocallyProjective K b)
    (hdf : ∀ s : Spec (.of K), topologicalKrullDim ↥((ι ≫ g).base ⁻¹' {s}) ≤ d)
    (hfac : (𝟙 W' ≫ ι') ≫ g = ((𝟙 W' ≫ b) ≫ ι) ≫ g) (fac'' : (𝟙 W' ≫ ι') ≫ g = (𝟙 W' ≫ b) ≫ ι ≫ g)
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K K)))]
    (hS : IsUnit (ℓ : Γ(Spec (.of K), ⊤))) (ν : ℕ) :
    haveI : ∀ x, ((lerayShriekAb (𝟙 W') b).obj ((CurveTr.Dsh ℓ W' ⋙ DerivedCategory.Plus.singleFunctor _ 0).obj x)).IsLE
        ((2 * 0 : ℕ) : ℤ) := fun x => finiteFirst_isLE_first ℓ (𝟙 W') b x
    haveI : IsFinite (openFiniteModel (𝟙 W') b).p := (inferInstance : IsFinite b)
    haveI : LocallyQuasiFinite (𝟙 W' ≫ b) := inferInstance
    KcCornerHyp (CurveTr.Lseq ℓ) (constantSheaf (smallEtaleSiteTopology W') Ab.{1}) (shriek (𝟙 W' ≫ ι')) (RfShriek.higher (𝟙 W') b 0)
      (shriek ι) (higherDirectImage g (2 * d)) (higherDirectImage g (2 * d)) (terminalEvaluation (Spec (.of K)))
      (finiteChartCorner ℓ hℓ K d (𝟙 W' ≫ b) (openFiniteModel (𝟙 W') b) hbproj ({ P := X, j := ι, p := g, fac := rfl } : Model (ι ≫ g)) hproj hdf rfl
        ({ P := X, j := 𝟙 W' ≫ ι', p := g, fac := fac'' } : Model ((𝟙 W' ≫ b) ≫ ι ≫ g)) hproj) ν
      ((terminalEvaluation (Spec (.of K))).map ((lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K K))) (𝟙 W' ≫ ι') g ι g (𝟙 W') b hproj hproj
          hbproj hfac d 0 ℓ hdf hS (CurveTr.Dsh ℓ W') (constantLevelComplex_isLevel ℓ W')
          (fun x y => constantLevelShriek_isPrimary ℓ (𝟙 W') b x y)).hom.app ν)) := by
  haveI : ∀ x, ((lerayShriekAb (𝟙 W') b).obj ((CurveTr.Dsh ℓ W' ⋙ DerivedCategory.Plus.singleFunctor _ 0).obj x)).IsLE
      ((2 * 0 : ℕ) : ℤ) := fun x => finiteFirst_isLE_first ℓ (𝟙 W') b x
  haveI : IsFinite (openFiniteModel (𝟙 W') b).p := (inferInstance : IsFinite b)
  haveI : LocallyQuasiFinite (𝟙 W' ≫ b) := inferInstance
  exact kc_of_heq _ _ _ _ _ _ _ _ _ ν _ _ (by rfl) (by rfl) (by exact HEq.rfl)
    (WeilConjectures.Etale.br_inst ℓ hℓ g hproj d ι ι' b hbproj hdf hfac fac'' hS ν)

end WeilConjectures.Etale
end

end
