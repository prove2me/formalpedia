-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.homologyMap_betaBC
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:01:00.7659+00:00
-- url     : https://prove2.me/submissions/ade056b8-9800-41b3-a51b-17906191e7dd

import Mathlib
import Definitions.hex_65.hex_ba.Def_WeilConjectures_TraceFormula_ProjBCHomologyHeavy
import Theorems.hex_12.hex_d1.Thm_WeilConjectures_TraceFormula_Proj_mapExactFunctor_extMk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.homologyMap_betaBC`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Pi

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] (G : C ⥤ D)
  [G.Additive] [G.PreservesHomology]

end Pi

section Square

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F)
  (R' : InjectiveResolution ((smallEtalePullback g').obj F))
  (ψ : ((smallEtalePullback g').mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)

variable (hψ : (smallEtalePullback g').map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

set_option maxHeartbeats 1600000 in
include hψ in

/-- Base change on higher direct images through resolutions -/
theorem _root_.solution (n : ℕ) :
    (smallEtalePullback g).map (higherDirectImageIsoHomology f R n).hom ≫
        (homologyMapExactIso (smallEtalePullback g)
          (((smallEtalePushforward f).mapHomologicalComplex _).obj R.cocomplex) (n + 1)).inv ≫
        HomologicalComplex.homologyMap (betaBC h R R' ψ) (n + 1) =
      higherDirectImageBaseChange h (n + 1) F ≫ (higherDirectImageIsoHomology f' R' n).hom := by
  apply ((smallEtalePullbackPushforwardAdjunction g).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, higherDirectImageBaseChange]
  conv_rhs => rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  apply ((sheafificationAdjunction (smallEtaleSiteTopology X) Ab.{u + 1}).homEquiv _ _).injective
  ext U x
  obtain ⟨cc, hc, rfl⟩ := R.extMk_surjective x (n + 2) rfl
  set K := ((smallEtalePushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex
  set K' := ((smallEtalePushforward f').mapHomologicalComplex (ComplexShape.up ℕ)).obj R'.cocomplex
  set t₁ := (homologyMapExactIso (smallEtalePullback g) K (n + 1)).inv ≫
    HomologicalComplex.homologyMap (betaBC h R R' ψ) (n + 1)
  simp only [Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app, NatTrans.comp_app,
    ConcreteCategory.comp_apply, Functor.map_comp]
  erw [isoHomology_apply f R n, toPush_apply h (n + 1) F U.unop]
  erw [isoHomology_apply f' R' n]
  rw [relHToHomology_app_apply, relHToHomology_app_apply, extToHomology_extMk,
    relHBaseChange_apply, mapExactFunctor_extMk (smallEtalePullback g') R R' ψ hψ,
    InjectiveResolution.mk₀_comp_extMk,
    extToHomology_extMk]
  rw [cocycleClass, cocycleClass]
  set z := K.liftCycles (trFree (smallEtaleSiteTopology X) (smallEtaleBaseChange f) U.unop _ cc)
    (n + 2) (by simp) (trFree_comp_d _ _ R n hc) ≫ K.homologyπ (n + 1) with hz
  have key : z ≫ (smallEtalePullbackPushforwardAdjunction g).unit.app _ ≫
      (smallEtalePushforward g).map t₁ = pushP g U.unop _
        ((pullbackFreeIso g U.unop).inv ≫ (smallEtalePullback g).map z ≫ t₁) := by
    rw [← homEquiv_pullbackFreeIso_hom, Iso.hom_inv_id_assoc, Adjunction.homEquiv_unit,
      Functor.map_comp]
    exact (smallEtalePullbackPushforwardAdjunction g).unit.naturality_assoc z _
  refine Eq.trans (b := homFreeSheafEquiv (smallEtaleSiteTopology X) U.unop _
    (z ≫ (smallEtalePullbackPushforwardAdjunction g).unit.app _ ≫
      (smallEtalePushforward g).map t₁)) ?_ ?_
  · rw [homFreeSheafEquiv_comp, homFreeSheafEquiv_comp]
    rfl
  rw [key, homFreeSheafEquiv_pushP]
  congr 1
  have hπ := map_liftCycles_homologyπ (smallEtalePullback g) K n
    (trFree (smallEtaleSiteTopology X) (smallEtaleBaseChange f) U.unop _ cc)
    (trFree_comp_d _ _ R n hc)
  rw [hz, show t₁ = (homologyMapExactIso (smallEtalePullback g) K (n + 1)).inv ≫
    HomologicalComplex.homologyMap (betaBC h R R' ψ) (n + 1) from rfl, reassoc_of% hπ,
    HomologicalComplex.homologyπ_naturality, HomologicalComplex.liftCycles_comp_cyclesMap_assoc,
    HomologicalComplex.comp_liftCycles_assoc]
  have e : ∀ (k₁ k₂ : freeSheaf (smallEtaleSiteTopology X')
      ((smallEtaleBaseChange g).obj U.unop) ⟶ K'.X (n + 1)) (h₁ h₂), k₁ = k₂ →
      K'.liftCycles k₁ (n + 2) (by simp) h₁ = K'.liftCycles k₂ (n + 2) (by simp) h₂ := by
    rintro _ _ _ _ rfl
    rfl
  exact congrArg (· ≫ K'.homologyπ (n + 1))
    (e _ _ _ _ (trFree_betaBC h R R' ψ U.unop (n + 1) cc))

end Square

end WeilConjectures.TraceFormula.Proj
end

end
