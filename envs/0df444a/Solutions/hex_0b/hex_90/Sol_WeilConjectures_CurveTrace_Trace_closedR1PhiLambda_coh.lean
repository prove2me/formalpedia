-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.closedR1PhiLambda_coh
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T11:01:13.558556+00:00
-- url     : https://prove2.me/submissions/3800741f-2b12-4827-9d06-d6abeb948829

import Mathlib
import Theorems.hex_5a.hex_fd.Thm_WeilConjectures_CurveTrace_Trace_closedShriekPhiAb_coh

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Trace.closedR1PhiLambda_coh`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CompactFrobenius
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ) {U X V Y : Scheme.{0}}
  (j : U ⟶ X) [IsOpenImmersion j] (f : Y ⟶ X)
  (p : V ⟶ U) (j' : V ⟶ Y) [IsOpenImmersion j'] (H : IsPullback p j' j f)

theorem nativeShriekPullbackIso_forget :
    ((Functor.whiskeringRight (Sheaves U n) (Sheaves Y n)
      (SmallEtaleAbelianSheaf Y)).obj (forgetFunctor Y n)).map
        (nativeShriekPullbackIso n j f p j' H).hom =
      (shriekPullbackForgetIso n j f p j' H).hom :=
  ((Functor.FullyFaithful.ofFullyFaithful (forgetFunctor Y n)).whiskeringRight
    (Sheaves U n)).map_preimage (shriekPullbackForgetIso n j f p j' H).hom

end WeilConjectures.CurveTrace.CompactFrobenius
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.PullbackCoh

open ParallelComponents.Pasting

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Setting

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]
  (σ : Xb ⟶ Xb)
  (F' : Ub' ⟶ Ub')
  (H' : IsPullback F' (ι ≫ iU) (ι ≫ iU) σ)

end Setting

section Setting2

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]
  (σ : Xb ⟶ Xb)
  (F' : Ub' ⟶ Ub')
  (H' : IsPullback F' (ι ≫ iU) (ι ≫ iU) σ)

end Setting2

section Geom

open WeilConjectures.CurveTrace.Trace CompactFrobenius

variable {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U U' : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (j' : U' ⟶ U) [IsOpenImmersion j']

end Geom

section LambdaForget

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

variable (n : ℕ)

theorem forget_nativeShriekPullbackIso_app {U X V Y : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    (f : Y ⟶ X) (q : V ⟶ U) (j' : V ⟶ Y) [IsOpenImmersion j'] (H : IsPullback q j' j f)
    (M : Sheaves U n) :
    (forgetFunctor Y n).map ((nativeShriekPullbackIso n j f q j' H).hom.app M) =
      (coefficientPullbackForgetIso n f).hom.app ((nativeShriek j n).obj M) ≫
        (shriekCartesianIso j f q j' H).hom.app ((forgetFunctor U n).obj M) ≫
        (shriek j').map ((coefficientPullbackForgetIso n q).inv.app M) := by
  refine (NatTrans.congr_app (nativeShriekPullbackIso_forget n j f q j' H) M).trans ?_
  simp [shriekPullbackForgetIso, nativeShriekForgetIso]
  exact Category.comp_id _

theorem forget_coefficientDescentIso_app {X Y : Scheme.{0}} (π : Y ⟶ X) (F : End Y)
    (h : F ≫ π = π) (Z : Sheaves X n) :
    (forgetFunctor Y n).map ((coefficientDescentIso n π F h).hom.app Z) =
      (coefficientPullbackForgetIso n F).hom.app ((coefficientPullback n π).obj Z) ≫
        (smallEtalePullback F).map ((coefficientPullbackForgetIso n π).hom.app Z) ≫
        (descIso π F h).hom.app ((forgetFunctor X n).obj Z) ≫
        (coefficientPullbackForgetIso n π).inv.app Z := by
  refine (NatTrans.congr_app (((Functor.FullyFaithful.ofFullyFaithful (forgetFunctor Y n)).whiskeringRight
    (Sheaves X n)).map_preimage (coefficientDescentForgetIso n π F h).hom) Z).trans ?_
  simp only [coefficientDescentForgetIso, descIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Category.assoc,
    Category.id_comp]
  all_goals rfl

section PhiLambda

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

end PhiLambda

section PhiLambdaCoh

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]
  (σ : Xb ⟶ Xb)
  (F' : Ub' ⟶ Ub')
  (H' : IsPullback F' (ι ≫ iU) (ι ≫ iU) σ)

end PhiLambdaCoh

end LambdaForget

section PhiLambdaGen

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

variable (n : ℕ)
  {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U)
  [IsOpenImmersion j']
  (ι : Ub' ⟶ Ub)
  [IsOpenImmersion ι]
  (iU : Ub ⟶ Xb)
  [IsOpenImmersion iU]

variable (iU' : Ub' ⟶ Xb)
  [IsOpenImmersion iU']

end PhiLambdaGen

section OpenSide

open WeilConjectures.CurveTrace.Trace CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U U' : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (j' : U' ⟶ U) [IsOpenImmersion j']

variable (L : CochainComplex (Sheaves U' n) ℤ) (m : ℤ) [L.IsStrictlyGE m]
  [CochainComplex.IsStrictlyGE (((nativeShriek j' n).mapHomologicalComplex (ComplexShape.up ℤ)).obj L) m]

end OpenSide

end WeilConjectures.CurveTrace.PullbackCoh
end

end

section

set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section BaseChange

variable (n : ℕ) {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) [IsFinite g] (σ : Y ⟶ Y) [IsIso σ]
  (σ' : Y' ⟶ Y') [IsIso σ'] (hσ : σ' ≫ g = g ≫ σ)

theorem bcΛ_forget (M : Sheaves Y' n) :
    (forgetFunctor Y n).map ((bcΛ n g σ σ' hσ).app M) = (bcForget n g σ σ' hσ).app M :=
  NatTrans.congr_app (((Functor.FullyFaithful.ofFullyFaithful (forgetFunctor Y n)).whiskeringRight
    _).map_preimage (bcForget n g σ σ' hσ)) M

end BaseChange

section ClosedR1Ab

variable {Xb Ub Zb Zh : Scheme.{0}} (ι : Ub ⟶ Xb) [IsOpenImmersion ι] (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib] (ip : Zh ⟶ Ub) [IsClosedImmersion ip] (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ] (S1 : IsPullback ip ιZ ι ib)

variable (σ : Xb ⟶ Xb)
  (σZ : Zb ⟶ Zb)
  (F : Ub ⟶ Ub)
  (FZ : Zh ⟶ Zh)
  (Hι : IsPullback F ι ι σ)
  (HιZ : IsPullback FZ ιZ ιZ σZ)
  (H' : IsPullback FZ ip ip F)

variable {Z U : Scheme.{0}} (iZ : Z ⟶ U) (π : Ub ⟶ U) (πZ : Zh ⟶ Z) (H : IsPullback πZ ip iZ π)

theorem closedR1BetaAb_naturality {T Wb Vb : Scheme.{0}} (j : Wb ⟶ Vb) [IsOpenImmersion j]
    (s : Vb ⟶ Vb) (Fj : Wb ⟶ Wb) (Hj : IsPullback Fj j j s) (q : Wb ⟶ T) (hq : Fj ≫ q = q)
    {A A' : SmallEtaleAbelianSheaf T} (x : A ⟶ A') :
    (smallEtalePullback s).map ((shriek j).map ((smallEtalePullback q).map x)) ≫
        closedShriekBetaAb j s Fj Hj q hq A' =
      closedShriekBetaAb j s Fj Hj q hq A ≫ (shriek j).map ((smallEtalePullback q).map x) := by
  have n1 := (ParallelComponents.Pasting.shriekCartesianIso j s Fj j Hj).hom.naturality
    ((smallEtalePullback q).map x)
  have n2 := (PullbackCoh.descIso q Fj hq).hom.naturality x
  simp only [Functor.comp_map] at n1 n2
  simp only [closedShriekBetaAb, Category.assoc]
  rw [reassoc_of% n1, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, n2]

variable (hπ : F ≫ π = π) (hπZ : FZ ≫ πZ = πZ)

end ClosedR1Ab

section ClosedR1Lambda

variable (n : ℕ)

set_option maxHeartbeats 400000 in

theorem closedR1_forget_beta {T Wb Vb : Scheme.{0}} (j : Wb ⟶ Vb) [IsOpenImmersion j] (s : Vb ⟶ Vb)
    (Fj : Wb ⟶ Wb) (Hj : IsPullback Fj j j s) (q : Wb ⟶ T) (hq : Fj ≫ q = q) (M : Sheaves T n) :
    (forgetFunctor Vb n).map (closedShriekBetaΛ n j s Fj Hj q hq M) =
      (coefficientPullbackForgetIso n s).hom.app ((nativeShriek j n).obj ((coefficientPullback n q).obj M)) ≫
        (smallEtalePullback s).map ((shriek j).map ((coefficientPullbackForgetIso n q).hom.app M)) ≫
        closedShriekBetaAb j s Fj Hj q hq ((forgetFunctor T n).obj M) ≫
        (shriek j).map ((coefficientPullbackForgetIso n q).inv.app M) := by
  have nS := (ParallelComponents.Pasting.shriekCartesianIso j s Fj j Hj).hom.naturality
    ((coefficientPullbackForgetIso n q).hom.app M)
  simp only [Functor.comp_map, Functor.comp_obj] at nS
  rw [closedShriekBetaΛ, CategoryTheory.Functor.map_comp, PullbackCoh.forget_nativeShriekPullbackIso_app,
    nativeShriek_forget_map, PullbackCoh.forget_coefficientDescentIso_app]
  simp only [closedShriekBetaAb, CategoryTheory.Functor.map_comp, Category.assoc,
    PullbackCoh.fmap_inv_hom_assoc]
  rw [reassoc_of% nS]

variable {Xb Ub Zb Zh Z U : Scheme.{0}} (ι : Ub ⟶ Xb) [IsOpenImmersion ι] (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib] (ip : Zh ⟶ Ub) [IsClosedImmersion ip] (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ] (S1 : IsPullback ip ιZ ι ib)
  (iZ : Z ⟶ U) (π : Ub ⟶ U) (πZ : Zh ⟶ Z) (H : IsPullback πZ ip iZ π)

variable (σ : Xb ⟶ Xb) [IsIso σ] (σZ : Zb ⟶ Zb) [IsIso σZ] (hσ : σZ ≫ ib = ib ≫ σ)
  (F : Ub ⟶ Ub) (FZ : Zh ⟶ Zh) (Hι : IsPullback F ι ι σ) (HιZ : IsPullback FZ ιZ ιZ σZ)
  (H' : IsPullback FZ ip ip F) (hπ : F ≫ π = π) (hπZ : FZ ≫ πZ = πZ)

include H' in
set_option maxHeartbeats 400000 in

/-- The closed comparison is compatible with Frobenius-type maps, $\mathbb Z/n$-modules -/
theorem _root_.solution (N : Sheaves Z n) :
    (coefficientPullback n σ).map (closedShriekPhiΛ n ι ib ip ιZ S1 iZ π πZ H N) ≫
        (bcΛ n ib σ σZ hσ).app ((nativeShriek ιZ n).obj ((coefficientPullback n πZ).obj N)) ≫
        (CoefficientFibre.coefficientPushforward n ib).map (closedShriekBetaΛ n ιZ σZ FZ HιZ πZ hπZ N) =
      closedShriekBetaΛ n ι σ F Hι π hπ ((CoefficientFibre.coefficientPushforward n iZ).obj N) ≫
        closedShriekPhiΛ n ι ib ip ιZ S1 iZ π πZ H N := by
  apply (forgetFunctor Xb n).map_injective
  have hAb := closedShriekPhiAb_coh ι ib ip ιZ S1 σ σZ F FZ Hι HιZ (bcSquare ib σ σZ hσ) H' iZ π πZ H
    hπ hπZ ((forgetFunctor Z n).obj N)
  have nβ := closedR1BetaAb_naturality ι σ F Hι π hπ
    ((CoefficientFibre.coefficientPushforwardForgetIso n iZ).hom.app N)
  have hbc : (smallEtalePullback σ).map ((smallEtalePushforward ib).map ((shriek ιZ).map
        ((coefficientPullbackForgetIso n πZ).inv.app N))) ≫
      (bcMap (bcSquare ib σ σZ hσ)).app
        ((forgetFunctor Zb n).obj ((nativeShriek ιZ n).obj ((coefficientPullback n πZ).obj N))) ≫
      (smallEtalePushforward ib).map ((smallEtalePullback σZ).map ((shriek ιZ).map
        ((coefficientPullbackForgetIso n πZ).hom.app N))) =
      (bcMap (bcSquare ib σ σZ hσ)).app
        ((shriek ιZ).obj ((smallEtalePullback πZ).obj ((forgetFunctor Z n).obj N))) := by
    have h := (bcMap (bcSquare ib σ σZ hσ)).naturality
      ((shriek ιZ).map ((coefficientPullbackForgetIso n πZ).inv.app N))
    simp only [Functor.comp_map, Functor.comp_obj] at h
    erw [reassoc_of% h]
    simp only [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
      Functor.comp_obj]
    try exact Category.comp_id _
  simp only [Functor.comp_map, Functor.comp_obj] at nβ
  simp only [CategoryTheory.Functor.map_comp, PullbackCoh.forget_pullback_map, bcΛ_forget,
    closedShriek_forget_push_map, closedR1_forget_beta, closedShriekPhiΛ_forget, bcForget,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, closedShriekeS, closedShriekeT, Iso.trans_hom,
    Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv,
    Category.id_comp, Category.comp_id, Category.assoc, Iso.inv_hom_id_app_assoc,
    PullbackCoh.fmap_inv_hom_assoc, Functor.comp_obj]
  rw [reassoc_of% hbc, reassoc_of% hAb, ← reassoc_of% nβ]

end ClosedR1Lambda

section Closed

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U Z : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (iZ : Z ⟶ U) [IsClosedImmersion iZ]

variable [IsProper c] [IsProper (iZ ≫ jX ≫ c)]

variable (P : CochainComplex (Sheaves Z n) ℤ) (m : ℤ) [P.IsStrictlyGE m]
  [CochainComplex.IsStrictlyGE (((CoefficientFibre.coefficientPushforward n iZ).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj P) m]

end Closed

end WeilConjectures.CurveTrace.Trace
end

end
