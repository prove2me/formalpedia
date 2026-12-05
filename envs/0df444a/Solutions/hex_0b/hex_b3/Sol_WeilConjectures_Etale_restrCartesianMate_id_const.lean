-- Prove2me | solution 1 for WeilConjectures.Etale.restrCartesianMate_id_const
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:46:55.370881+00:00
-- url     : https://prove2.me/submissions/dba2a124-1e1d-44ba-a6ad-f3e4ee77ff84

import Mathlib
import Definitions.hex_e5.hex_ba.Def_WeilConjectures_Etale_TraceFlatSupportRestrictionPullback
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.restrCartesianMate_id_const`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

lemma pullbackCongr_constIso {A B : Scheme.{0}} {f g : A ⟶ B} (h : f = g) (M : Ab.{1}) :
    (pullbackCongr h).hom.app (const B M) ≫ (constIso g M).hom = (constIso f M).hom := by
  subst h
  simp [pullbackCongr]

variable {Z X Y Z₂ : Scheme.{0}} (i : Z ⟶ X) (σ : Y ⟶ X) (i₂ : Z₂ ⟶ Y) (τ : Z₂ ⟶ Z)
  (hsq : i₂ ≫ σ = τ ≫ i)

lemma sqPullIso_hom : (sqPullIso i σ i₂ τ hsq).hom = (smallEtalePullbackComp τ i).inv ≫
    (pullbackCongr hsq.symm).hom ≫ (smallEtalePullbackComp i₂ σ).hom := rfl

lemma sqPullIso_hom_app_aux (F : SmallEtaleAbelianSheaf X) : (sqPullIso i σ i₂ τ hsq).hom.app F =
    (smallEtalePullbackComp τ i).inv.app F ≫
      ((pullbackCongr hsq.symm).hom ≫ (smallEtalePullbackComp i₂ σ).hom).app F := by
  rw [sqPullIso_hom]; rfl

lemma sqPullIso_hom_app (F : SmallEtaleAbelianSheaf X) : (sqPullIso i σ i₂ τ hsq).hom.app F =
    (smallEtalePullbackComp τ i).inv.app F ≫ (pullbackCongr hsq.symm).hom.app F ≫
      (smallEtalePullbackComp i₂ σ).hom.app F := by
  rw [sqPullIso_hom_app_aux, NatTrans.comp_app]

lemma sqPullIso_const (M : Ab.{1}) :
    (sqPullIso i σ i₂ τ hsq).hom.app (const X M) ≫ (smallEtalePullback i₂).map (constIso σ M).hom ≫
        (constIso i₂ M).hom =
      (smallEtalePullback τ).map (constIso i M).hom ≫ (constIso τ M).hom := by
  have h₁ : (smallEtalePullbackComp i₂ σ).hom.app (const X M) ≫
      (smallEtalePullback i₂).map (constIso σ M).hom ≫ (constIso i₂ M).hom =
        (constIso (i₂ ≫ σ) M).hom := by
    rw [← constIso_comp_hom σ i₂ M, Iso.hom_inv_id_app_assoc]
  rw [sqPullIso_hom_app, Category.assoc, Category.assoc, h₁, pullbackCongr_constIso hsq.symm M]
  exact constIso_comp_hom i τ M

variable [IsClosedImmersion i] [IsClosedImmersion i₂]

end WeilConjectures.TraceFormula.Additivity
end

end

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale WeilConjectures.CurveTrace

namespace WeilConjectures.CurveTrace.Godement
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb

variable {Y : Scheme.{0}} (F : SmallEtaleAbelianSheaf Y)

theorem constIso_id_eq (B : Ab.{1}) : constIso (𝟙 Y) B = (smallEtalePullbackId Y).app (const Y B) := by
  ext1
  rw [constIso, smallEtalePullbackConstantIso_id]
  simp

end WeilConjectures.CurveTrace.Godement

open WeilConjectures.CurveTrace.ParallelComponents
namespace WeilConjectures.CurveTrace.Twist
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

variable {k : Type}
  [Field k]
  [Finite k]
  {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k))
  [IsProper c]
  {M : Type}
  [AddCommGroup M]
  [Finite M]
  (n : ℕ)
  (p : ℕ)
  [Fact p.Prime]
  [CharP k p]

variable [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]

end WeilConjectures.CurveTrace.Twist
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso sqPullIso_const)
open WeilConjectures.Etale.TraceFlat (restrCartesianMate restrCartesianMate_eq_sqPullIso)
open WeilConjectures.CurveTrace.Godement (constIso_id_eq)

local notation "PB" => smallEtalePullback

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private lemma rt_iso_id_map {𝒞 : Type*} [Category* 𝒞] (F : 𝒞 ⥤ 𝒞) (η : F ≅ 𝟭 𝒞) (A : 𝒞) :
    F.map (η.hom.app A) = η.hom.app (F.obj A) := by
  have n := η.hom.naturality (η.hom.app A)
  simp only [Functor.id_map] at n
  exact (cancel_mono (η.hom.app A)).1 n

/-- The restriction mate of the trivial square on constant sheaves -/
theorem _root_.solution {W X : Scheme.{0}} (σ' : W ⟶ X) [IsOpenImmersion σ']
    (hj : IsPullback (𝟙 W) (𝟙 W) σ' σ') (Λ : Ab.{1}) :
    (PB (𝟙 W)).map (constIso σ' Λ).inv ≫ (PB (𝟙 W)).map ((restrIsoPullback σ').inv.app (const X Λ)) ≫
        (restrCartesianMate σ' σ' (𝟙 W) (𝟙 W) hj).app (const X Λ) ≫ (restr (𝟙 W)).map (constIso σ' Λ).hom =
      (restrIdIso W).inv.app ((PB (𝟙 W)).obj (const W Λ)) ≫ (restr (𝟙 W)).map (constIso (𝟙 W) Λ).hom := by
  rw [← cancel_mono ((restrIsoPullback (𝟙 W)).hom.app (const W Λ))]
  have n1 := (restrIsoPullback (𝟙 W)).hom.naturality (constIso σ' Λ).hom
  have n2 := (restrIsoPullback (𝟙 W)).hom.naturality (constIso (𝟙 W) Λ).hom
  have e := restrCartesianMate_eq_sqPullIso σ' σ' (𝟙 W) (𝟙 W) hj (const X Λ)
  have s := sqPullIso_const σ' σ' (𝟙 W) (𝟙 W) hj.w.symm Λ
  have s' : (sqPullIso σ' σ' (𝟙 W) (𝟙 W) hj.w.symm).hom.app (const X Λ) ≫ (PB (𝟙 W)).map (constIso σ' Λ).hom =
      (PB (𝟙 W)).map (constIso σ' Λ).hom := by
    rw [← cancel_mono (constIso (𝟙 W) Λ).hom, Category.assoc, s]
  simp only [Category.assoc]
  rw [n1, reassoc_of% e, s']
  simp only [← Functor.map_comp, Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id]
  rw [n2]
  simp only [restrIdIso, Iso.trans_inv, NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [constIso_id_eq, Iso.app_hom, rt_iso_id_map (PB (𝟙 W)) (smallEtalePullbackId W), Iso.inv_hom_id_app]
  rfl

end WeilConjectures.Etale
end

end
