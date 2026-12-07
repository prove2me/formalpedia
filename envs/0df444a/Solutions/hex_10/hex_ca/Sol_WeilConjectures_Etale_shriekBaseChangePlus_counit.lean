-- Prove2me | solution 1 for WeilConjectures.Etale.shriekBaseChangePlus_counit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T15:57:21.045925+00:00
-- url     : https://prove2.me/submissions/a4656fc5-2cef-4966-813d-079a60d3016a

import Mathlib
import Definitions.hex_54.hex_47.Def_WeilConjectures_Etale_ShriekBaseChangePlusCounitDefs
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate
import Theorems.hex_c5.hex_b9.Thm_WeilConjectures_TraceFormula_Glue_conj_eq_of_unit
import Theorems.hex_5c.hex_fb.Thm_WeilConjectures_Homological_derivedSquareIso_counit

attribute [local instance] WeilConjectures.Etale.o3bc5fcSolShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriekBaseChangePlus_counit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Conj

variable {C D : Type*} [Category C] [Category D]

theorem conj_leftAdjointUniq_ofNatIsoRight {F F' : C ⥤ D} {G G' : D ⥤ C} (adj1 : F ⊣ G)
    (adj2 : F' ⊣ G') (e : G' ≅ G) :
    conjugateEquiv adj2 adj1 (adj1.leftAdjointUniq (adj2.ofNatIsoRight e)).hom = e.hom := by
  apply conj_eq_of_unit
  intro c
  rw [Adjunction.unit_leftAdjointUniq_hom_app, unit_ofNatIsoRight_app]

end Conj

end WeilConjectures.TraceFormula.Glue
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting
open WeilConjectures.TraceFormula.Glue (conj_leftAdjointUniq_ofNatIsoRight)

namespace WeilConjectures.Etale.TraceFlat

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward
local notation "adj" => smallEtalePullbackPushforwardAdjunction

variable {U P U' P' : Scheme.{0}} (j : U ⟶ P) [Etale j]
  (i : P' ⟶ P) (u : U' ⟶ U) (j' : U' ⟶ P') [Etale j']
  (h : IsPullback u j' j i)

set_option backward.isDefEq.respectTransparency.types false in
private theorem shriekCartesian_conjugate_inv :
    conjugateEquiv ((shriekAdj j).comp (adj i)) ((adj u).comp (shriekAdj j'))
      (shriekCartesianIso j i u j' h).inv =
    (restrCartesianPushforwardIso j i u j' h).hom := by
  let a := (shriekAdj j).comp (adj i)
  let b := (adj u).comp (shriekAdj j')
  let e := restrCartesianPushforwardIso j i u j' h
  let c := a.leftAdjointUniq (b.ofNatIsoRight e.symm)
  have hc : conjugateEquiv b a c.hom = e.inv :=
    conj_leftAdjointUniq_ofNatIsoRight a b e.symm
  have he : conjugateEquiv a b c.inv ≫ e.inv = 𝟙 _ := by
    rw [← hc, conjugateEquiv_comp, Iso.hom_inv_id, conjugateEquiv_id]
  change conjugateEquiv a b c.inv = e.hom
  apply (cancel_mono e.inv).1
  exact he.trans e.hom_inv_id.symm

set_option backward.isDefEq.respectTransparency.types false in
private theorem shriekCartesian_mate_inv :
    (mateEquiv (shriekAdj j) (shriekAdj j') (shriekCartesianIso j i u j' h).inv).natTrans =
      restrCartesianMate j i u j' h := by
  let C := (shriekCartesianIso j i u j' h).inv
  let α : TwoSquare (PB u) (shriek j) (shriek j') (PB i) := C
  let m := mateEquiv (G := restr j) (H := restr j') (adj i) (adj u)
  let β := mateEquiv (shriekAdj j) (shriekAdj j') α
  let R := (restrCartesianPushforwardIso j i u j' h).hom
  have hm : (m β).natTrans = R :=
    (iterated_mateEquiv_conjugateEquiv (shriekAdj j) (shriekAdj j') (adj u) (adj i) α).trans
      (shriekCartesian_conjugate_inv j i u j' h)
  have he : m β = (show TwoSquare (PF i) (restr j') (restr j) (PF u) from R) :=
    (TwoSquare.equivNatTrans _ _ _ _).injective hm
  exact congrArg (fun q ↦ q.natTrans) ((m.apply_eq_iff_eq_symm_apply).1 he)

end WeilConjectures.Etale.TraceFlat
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (exactDerivedAdjunction)
open WeilConjectures.Etale.TraceFlat (restrCartesianMate)

open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj

namespace WeilConjectures.Homological

variable {A B C D : Type*}
  [Category* A]
  [Category* B]
  [Category* C]
  [Category* D]
  [Abelian A]
  [Abelian B]
  [Abelian C]
  [Abelian D]
  [HasDerivedCategory A]
  [HasDerivedCategory B]
  [HasDerivedCategory C]
  [HasDerivedCategory D]
  {L₁ : A ⥤ B}
  {R₁ : B ⥤ A}
  {L₂ : C ⥤ D}
  {R₂ : D ⥤ C}
  {G : A ⥤ C}
  {H : B ⥤ D}
  [L₁.Additive]
  [R₁.Additive]
  [L₂.Additive]
  [R₂.Additive]
  [G.Additive]
  [H.Additive]
  [PreservesFiniteLimits L₁]
  [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits R₁]
  [PreservesFiniteColimits R₁]
  [PreservesFiniteLimits L₂]
  [PreservesFiniteColimits L₂]
  [PreservesFiniteLimits R₂]
  [PreservesFiniteColimits R₂]
  [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]
  [PreservesFiniteLimits H]
  [PreservesFiniteColimits H]

end WeilConjectures.Homological

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

variable {U P U' P' : Scheme.{0}} {j : U ⟶ P} [IsOpenImmersion j] {i : P' ⟶ P} {u : U' ⟶ U}
  {j' : U' ⟶ P'} [IsOpenImmersion j'] (h : IsPullback u j' j i)

/-- Base change of the counit of $j_!\dashv j^*$ -/
theorem _root_.solution (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf P)) :
    (pullPlus (smallEtalePullback i)).map
        ((WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction j).counit.app M) =
      (shriekBaseChangePlus h).hom.app ((pullPlus (restr j)).obj M) ≫
        (pullPlus (shriek j')).map ((restrBaseChangePlus h).hom.app M) ≫
          (WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction j').counit.app
            ((pullPlus (smallEtalePullback i)).obj M) := by
  apply DerivedCategory.Plus.ι.map_injective
  have hσ : DerivedCategory.Plus.ι.map
      ((shriekBaseChangePlus h).hom.app ((pullPlus (restr j)).obj M)) =
        (derivedSquareIso (shriekCartesianIso j i u j' h).symm).inv.app
          (DerivedCategory.Plus.ι.obj ((pullPlus (restr j)).obj M)) :=
    congrArg (fun t ↦ t.app ((pullPlus (restr j)).obj M))
      (((ObjectProperty.fullyFaithfulι _).whiskeringRight _).map_preimage
        (X := pullPlus (shriek j) ⋙ pullPlus (smallEtalePullback i))
        (Y := pullPlus (smallEtalePullback u) ⋙ pullPlus (shriek j'))
        (Functor.isoWhiskerLeft DerivedCategory.Plus.ι
          (derivedSquareIso (shriekCartesianIso j i u j' h).symm)).inv)
  have hκ : DerivedCategory.Plus.ι.map ((restrBaseChangePlus h).hom.app M) =
      (derivedSquareIso (restrBaseChangeIso h)).hom.app (DerivedCategory.Plus.ι.obj M) :=
    congrArg (fun t ↦ t.app M)
      (((ObjectProperty.fullyFaithfulι _).whiskeringRight _).map_preimage
        (X := pullPlus (restr j) ⋙ pullPlus (smallEtalePullback u))
        (Y := pullPlus (smallEtalePullback i) ⋙ pullPlus (restr j'))
        (Functor.isoWhiskerLeft DerivedCategory.Plus.ι (derivedSquareIso (restrBaseChangeIso h))).hom)
  have hm : mateEquiv (shriekAdj j) (shriekAdj j') (shriekCartesianIso j i u j' h).symm.hom =
      (restrBaseChangeIso h).hom :=
    WeilConjectures.Etale.TraceFlat.shriekCartesian_mate_inv j i u j' h
  have hc := derivedSquareIso_counit (shriekAdj j) (shriekAdj j')
    (shriekCartesianIso j i u j' h).symm (restrBaseChangeIso h) hm (DerivedCategory.Plus.ι.obj M)
  have h1 : DerivedCategory.Plus.ι.map ((pullPlus (smallEtalePullback i)).map
      ((WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction j).counit.app M)) =
      (smallEtalePullback i).mapDerivedCategory.map (DerivedCategory.Plus.ι.map
        ((WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction j).counit.app M)) := rfl
  have h2 : DerivedCategory.Plus.ι.map ((pullPlus (shriek j')).map ((restrBaseChangePlus h).hom.app M)) =
      (shriek j').mapDerivedCategory.map (DerivedCategory.Plus.ι.map
        ((restrBaseChangePlus h).hom.app M)) := rfl
  have hε : ∀ {V W : Scheme.{0}} (k : V ⟶ W) [IsOpenImmersion k]
      (N : DerivedCategory.Plus (SmallEtaleAbelianSheaf W)),
      DerivedCategory.Plus.ι.map
        ((WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction k).counit.app N) =
        (exactDerivedAdjunction (shriekAdj k)).counit.app (DerivedCategory.Plus.ι.obj N) := by
    intro V W k _ N
    unfold WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction
    rw [Adjunction.map_restrictFullyFaithful_counit_app]
    change 𝟙 _ ≫ (shriek k).mapDerivedCategory.map (𝟙 _) ≫
      (exactDerivedAdjunction (shriekAdj k)).counit.app N.obj = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
    rfl
  simp only [Functor.map_comp]
  rw [h1, h2, hσ, hκ, hε, hε]
  erw [hc, Iso.inv_hom_id_app_assoc]
  rfl

end WeilConjectures.Etale
end

end
