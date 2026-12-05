-- Prove2me | Definitions.hex_79.hex_9f.Def_WeilConjectures_CurveTrace_TraceClosed
-- name    : WeilConjectures_CurveTrace_TraceClosed
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:20:01.50478+00:00
-- url     : https://prove2.me/theorems/799fd183-58fe-5f42-b159-b982a2f97d1c
-- title:
--   The closed part of the trace formula: comparisons over the closed complement
-- statement:
--   - `ambientIso`, `strictQIso`: isomorphisms in bounded-below derived categories of sheaves of $\mathbb Z/n$-modules from quasi-isomorphisms.
--   - `pushSectionsForgetIso`, `pushSectionsIso`, `pushedSectionsPlusIso`: global sections of a pushforward of $\mathbb Z/n$-module sheaves.
--   - `bcForget`, `bcΛ`, `bcPlus`: base change for a finite $g$ along automorphisms $\sigma$, $\sigma'$ with $\sigma'\circ g=g\circ\sigma$ (a cartesian square).
--   - Let $\bar X\supseteq\bar U$ be an open immersion $\iota$, $i_b:\bar Z\to\bar X$ a closed immersion, $i_p:Z_h\to\bar U$ a closed immersion and $\iota_Z:Z_h\to\bar Z$ an open immersion forming a cartesian square: `closedShriekTau`, `closedShriekPsi`: $i_b^{*}\iota_!i_{p*}M\cong\iota_{Z!}M$ and its adjoint $\iota_!i_{p*}\to i_{b*}\iota_{Z!}$; `closedShriekPhiAb`, `closedShriekPhiΛ`, with `closedShriekeS`, `closedShriekeT`: the version with a further base change, for abelian and for $\mathbb Z/n$-module sheaves; `closedShriekBetaAb`, `closedShriekBetaΛ`: Frobenius-type maps from a square with a self-map.
--   - For the closed part: `closedGeomMap`: $Z_{\bar\kappa}\to X_{\bar\kappa}$, a closed immersion (instance) commuting with Frobenius; `closedPushedTotal`, `closedPushedUnit`, `closedBc`, `closedTheta`, `closedBetaZ`: the pushed-forward total resolution and its Frobenius; `closedHatProj`, `closedHatIncl`, `closedLift`: the geometric open pieces, closed immersions (instances), `closedHatIncl` an isomorphism (instance); `closedShriekΦΛc`: the comparison in this situation.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 1 and 2: additivity of $\mathrm{Tr}(\pi^*_X|R\Gamma_c)$ along $0\to j_!j^{-1}K\to K\to i_*i^{-1}K\to0$ for a closed complement, and the case of dimension $0$, p. 19. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_13.hex_5c.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonFinite
import Definitions.hex_90.hex_ff.Def_WeilConjectures_CurveTrace_ShriekCartesianPaste
import Definitions.hex_a5.hex_77.Def_WeilConjectures_CurveTrace_TraceClosedShriek
import Definitions.hex_2a.hex_23.Def_WeilConjectures_CurveTrace_TraceCoefficientPushforward
import Definitions.hex_da.hex_05.Def_WeilConjectures_CurveTrace_TraceCurveNestedBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The closed part of the trace formula: comparisons over the closed complement -/

set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Ambient

variable (n : ℕ) {Y Y' : Scheme.{0}} (σ : Y ⟶ Y) [IsIso σ] (σ' : Y' ⟶ Y') [IsIso σ']

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

/-- An isomorphism in the bounded-below derived category transported along given identifications. -/
def ambientIso {A : DerivedCategory.Plus (Sheaves Y n)} {B : DerivedCategory.Plus (Sheaves Y' n)}
    {K : CochainComplex.Plus (Sheaves Y n)} {K' : CochainComplex.Plus (Sheaves Y' n)}
    (r : A ≅ DerivedCategory.Plus.Q.obj K) (r' : B ≅ DerivedCategory.Plus.Q.obj K')
    [IsIso ((nativeSections Y n).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj K))]
    [IsIso ((nativeSections Y' n).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj K'))]
    (Ψ : (nativeSections Y n).mapCochainComplexPlus.obj K ≅
      (nativeSections Y' n).mapCochainComplexPlus.obj K') :
    (nativeDerivedGlobalSections Y n).obj A ≅ (nativeDerivedGlobalSections Y' n).obj B :=
  acyclicVia n r ≪≫
    DerivedCategory.Plus.Qh.mapIso (functorHomotopyPlusIso (nativeSections Y n) K) ≪≫
    DerivedCategory.Plus.Qh.mapIso ((HomotopyCategory.Plus.quotient _).mapIso Ψ) ≪≫
    DerivedCategory.Plus.Qh.mapIso (functorHomotopyPlusIso (nativeSections Y' n) K').symm ≪≫
    (acyclicVia n r').symm

/-- The isomorphism in the derived category induced by a quasi-isomorphism. -/
def strictQIso {L K : CochainComplex.Plus (Sheaves Y n)} (u : L ⟶ K) [QuasiIso u.hom] :
    DerivedCategory.Plus.Q.obj L ≅ DerivedCategory.Plus.Q.obj K :=
  haveI : IsIso (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map u)) :=
    Localization.inverts _ (HomotopyCategory.Plus.quasiIso _) _
      (HomotopyCategory.Plus.quotient_map_mem_quasiIso u)
  asIso (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map u))

end Ambient

section Push

variable (n : ℕ) {Y Y' : Scheme.{0}} (g : Y' ⟶ Y)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

/-- Global sections of a pushforward, after forgetting the module structure. -/
def pushSectionsForgetIso :
    (CoefficientFibre.coefficientPushforward n g ⋙ nativeSections Y n) ⋙ forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1} ≅
      nativeSections Y' n ⋙ forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1} :=
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (CoefficientFibre.coefficientPushforward n g) (nativeSectionsForgetToHomIso Y n) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (CoefficientFibre.coefficientPushforwardForgetIso n g)
        (CompactSupportModel.sectionsFunctor (X := Y)) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (forgetFunctor Y' n)
        (NatIso.ofComponents (fun F => (pushforwardGlobalSectionsIso g F).symm) (by
          intro F H a
          change (CompactSupportModel.sectionsFunctor (X := Y)).map ((smallEtalePushforward g).map a) ≫
              (pushforwardGlobalSectionsIso g H).inv =
            (pushforwardGlobalSectionsIso g F).inv ≫ (CompactSupportModel.sectionsFunctor (X := Y')).map a
          rw [Iso.comp_inv_eq, Category.assoc, pushforwardGlobalSectionsIso_naturality,
            Iso.inv_hom_id_assoc])) ≪≫
      (nativeSectionsForgetToHomIso Y' n).symm)

/-- Global sections of a pushforward of `ZMod n`-module sheaves. -/
def pushSectionsIso :
    CoefficientFibre.coefficientPushforward n g ⋙ nativeSections Y n ≅ nativeSections Y' n :=
  liftModuleNatIso n (pushSectionsForgetIso n g)

/-- Global sections of a pushed-forward bounded-below complex. -/
def pushedSectionsPlusIso (K' : CochainComplex.Plus (Sheaves Y' n)) :
    (nativeSections Y n).mapCochainComplexPlus.obj
        ((CoefficientFibre.coefficientPushforward n g).mapCochainComplexPlus.obj K') ≅
      (nativeSections Y' n).mapCochainComplexPlus.obj K' :=
  ObjectProperty.isoMk _ (HomologicalComplex.Hom.isoOfComponents
    (fun q => (pushSectionsIso n g).app (K'.obj.X q))
    (fun q q' _ => ((pushSectionsIso n g).hom.naturality (K'.obj.d q q')).symm))

variable [IsFinite g]

end Push

section BaseChange

variable (n : ℕ) {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) [IsFinite g] (σ : Y ⟶ Y) [IsIso σ]
  (σ' : Y' ⟶ Y') [IsIso σ'] (hσ : σ' ≫ g = g ≫ σ)

include hσ in

theorem bcSquare : IsPullback σ' g g σ :=
  ParallelComponents.Comparison.finiteSemilinearSquare g (asIso σ) (asIso σ') hσ

/-- The base change map for a finite pushforward, on underlying abelian sheaves. -/
def bcForget : (CoefficientFibre.coefficientPushforward n g ⋙ coefficientPullback n σ) ⋙ forgetFunctor Y n ⟶
    (coefficientPullback n σ' ⋙ CoefficientFibre.coefficientPushforward n g) ⋙ forgetFunctor Y n :=
  (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (CoefficientFibre.coefficientPushforward n g) (coefficientPullbackForgetIso n σ).hom ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (CoefficientFibre.coefficientPushforwardForgetIso n g).hom (smallEtalePullback σ) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (forgetFunctor Y' n) (bcMap (bcSquare g σ σ' hσ)) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (coefficientPullbackForgetIso n σ').inv (smallEtalePushforward g) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (coefficientPullback n σ') (CoefficientFibre.coefficientPushforwardForgetIso n g).inv ≫
    (Functor.associator _ _ _).inv

/-- The base change map for a finite pushforward of `ZMod n`-module sheaves. -/
def bcΛ : CoefficientFibre.coefficientPushforward n g ⋙ coefficientPullback n σ ⟶
    coefficientPullback n σ' ⋙ CoefficientFibre.coefficientPushforward n g :=
  ((Functor.FullyFaithful.ofFullyFaithful (forgetFunctor Y n)).whiskeringRight _).preimage
    (bcForget n g σ σ' hσ)

/-- The base change map on bounded-below complexes. -/
def bcPlus (K' : CochainComplex.Plus (Sheaves Y' n)) :
    (coefficientPullback n σ).mapCochainComplexPlus.obj
        ((CoefficientFibre.coefficientPushforward n g).mapCochainComplexPlus.obj K') ⟶
      (CoefficientFibre.coefficientPushforward n g).mapCochainComplexPlus.obj
        ((coefficientPullback n σ').mapCochainComplexPlus.obj K') :=
  ObjectProperty.homMk ((NatTrans.mapHomologicalComplex (bcΛ n g σ σ' hσ) (ComplexShape.up ℤ)).app K'.obj)

end BaseChange

section ClosedR1Ab

variable {Xb Ub Zb Zh : Scheme.{0}} (ι : Ub ⟶ Xb) [IsOpenImmersion ι] (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib] (ip : Zh ⟶ Ub) [IsClosedImmersion ip] (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ] (S1 : IsPullback ip ιZ ι ib)

/-- The restriction to the closed part of an extension by zero of a closed pushforward. -/
def closedShriekTau (M : SmallEtaleAbelianSheaf Zh) :
    (smallEtalePullback ib).obj ((shriek ι).obj ((smallEtalePushforward ip).obj M)) ⟶
      (shriek ιZ).obj M :=
  (ParallelComponents.Pasting.shriekCartesianIso ι ib ip ιZ S1).hom.app
      ((smallEtalePushforward ip).obj M) ≫
    (shriek ιZ).map ((smallEtalePullbackPushforwardAdjunction ip).counit.app M :
      (smallEtalePullback ip).obj ((smallEtalePushforward ip).obj M) ⟶ M)

/-- The adjoint comparison `ι_! i_p* ⟶ i_b* ι_Z!`. -/
def closedShriekPsi (M : SmallEtaleAbelianSheaf Zh) :
    (shriek ι).obj ((smallEtalePushforward ip).obj M) ⟶
      (smallEtalePushforward ib).obj ((shriek ιZ).obj M) :=
  (smallEtalePullbackPushforwardAdjunction ib).unit.app
      ((shriek ι).obj ((smallEtalePushforward ip).obj M)) ≫
    (smallEtalePushforward ib).map (closedShriekTau ι ib ip ιZ S1 M)

theorem closedShriekPsi_transpose (M : SmallEtaleAbelianSheaf Zh) :
    (smallEtalePullback ib).map (closedShriekPsi ι ib ip ιZ S1 M) ≫
        ((smallEtalePullbackPushforwardAdjunction ib).counit.app ((shriek ιZ).obj M) :
          (smallEtalePullback ib).obj ((smallEtalePushforward ib).obj ((shriek ιZ).obj M)) ⟶
            (shriek ιZ).obj M) =
      closedShriekTau ι ib ip ιZ S1 M := by
  have h := ((smallEtalePullbackPushforwardAdjunction ib).homEquiv _ _).symm_apply_apply
    (closedShriekTau ι ib ip ιZ S1 M)
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_counit] at h
  exact h

include ιZ S1 in
theorem closedShriek_isEmpty : IsEmpty ↑(pullback (pullback.fst ι (jCompl ib)) ip) := by
  have := isEmpty_pullback_comp (jCompl ib) ib (pullback.snd ι (jCompl ib))
  exact Function.isEmpty ⇑(pullback.map (pullback.fst ι (jCompl ib)) ip
    (pullback.snd ι (jCompl ib) ≫ jCompl ib) ib (𝟙 _) ιZ ι
    (by rw [Category.id_comp]; exact pullback.condition) S1.w)

theorem closedShriekTau_isIso (M : SmallEtaleAbelianSheaf Zh) : IsIso (closedShriekTau ι ib ip ιZ S1 M) := by
  unfold closedShriekTau
  infer_instance

variable (σ : Xb ⟶ Xb) (σZ : Zb ⟶ Zb) (F : Ub ⟶ Ub) (FZ : Zh ⟶ Zh)
  (Hι : IsPullback F ι ι σ) (HιZ : IsPullback FZ ιZ ιZ σZ) (Hib : IsPullback σZ ib ib σ)
  (H' : IsPullback FZ ip ip F)

variable {Z U : Scheme.{0}} (iZ : Z ⟶ U) (π : Ub ⟶ U) (πZ : Zh ⟶ Z) (H : IsPullback πZ ip iZ π)

/-- The comparison with a further base change, for abelian sheaves. -/
def closedShriekPhiAb (G : SmallEtaleAbelianSheaf Z) :
    (shriek ι).obj ((smallEtalePullback π).obj ((smallEtalePushforward iZ).obj G)) ⟶
      (smallEtalePushforward ib).obj ((shriek ιZ).obj ((smallEtalePullback πZ).obj G)) :=
  (shriek ι).map ((bcMap H).app G) ≫ closedShriekPsi ι ib ip ιZ S1 ((smallEtalePullback πZ).obj G)

/-- The Frobenius-type map attached to a square with a self-map, for abelian sheaves. -/
def closedShriekBetaAb {T Wb Vb : Scheme.{0}} (j : Wb ⟶ Vb) [IsOpenImmersion j] (s : Vb ⟶ Vb)
    (Fj : Wb ⟶ Wb) (Hj : IsPullback Fj j j s) (q : Wb ⟶ T) (hq : Fj ≫ q = q)
    (A : SmallEtaleAbelianSheaf T) :
    (smallEtalePullback s).obj ((shriek j).obj ((smallEtalePullback q).obj A)) ⟶
      (shriek j).obj ((smallEtalePullback q).obj A) :=
  (ParallelComponents.Pasting.shriekCartesianIso j s Fj j Hj).hom.app ((smallEtalePullback q).obj A) ≫
    (shriek j).map ((PullbackCoh.descIso q Fj hq).hom.app A)

variable (hπ : F ≫ π = π) (hπZ : FZ ≫ πZ = πZ)

end ClosedR1Ab

section ClosedR1Lambda

variable (n : ℕ)

theorem closedShriek_forget_push_map {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) {A B : Sheaves Y' n} (x : A ⟶ B) :
    (forgetFunctor Y n).map ((CoefficientFibre.coefficientPushforward n g).map x) =
      (CoefficientFibre.coefficientPushforwardForgetIso n g).hom.app A ≫
        (smallEtalePushforward g).map ((forgetFunctor Y' n).map x) ≫
        (CoefficientFibre.coefficientPushforwardForgetIso n g).inv.app B := by
  have h := (CoefficientFibre.coefficientPushforwardForgetIso n g).hom.naturality x
  simp only [Functor.comp_map] at h
  rw [← reassoc_of% h, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

/-- The Frobenius-type map attached to a square with a self-map, for `ZMod n`-module sheaves. -/
def closedShriekBetaΛ {T Wb Vb : Scheme.{0}} (j : Wb ⟶ Vb) [IsOpenImmersion j] (s : Vb ⟶ Vb)
    (Fj : Wb ⟶ Wb) (Hj : IsPullback Fj j j s) (q : Wb ⟶ T) (hq : Fj ≫ q = q) (M : Sheaves T n) :
    (coefficientPullback n s).obj ((nativeShriek j n).obj ((coefficientPullback n q).obj M)) ⟶
      (nativeShriek j n).obj ((coefficientPullback n q).obj M) :=
  (nativeShriekPullbackIso n j s Fj j Hj).hom.app ((coefficientPullback n q).obj M) ≫
    (nativeShriek j n).map ((coefficientDescentIso n q Fj hq).hom.app M)

variable {Xb Ub Zb Zh Z U : Scheme.{0}} (ι : Ub ⟶ Xb) [IsOpenImmersion ι] (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib] (ip : Zh ⟶ Ub) [IsClosedImmersion ip] (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ] (S1 : IsPullback ip ιZ ι ib)
  (iZ : Z ⟶ U) (π : Ub ⟶ U) (πZ : Zh ⟶ Z) (H : IsPullback πZ ip iZ π)

/-- The underlying abelian sheaf of the source of the comparison. -/
def closedShriekeS (N : Sheaves Z n) :
    (forgetFunctor Xb n).obj ((nativeShriek ι n).obj ((coefficientPullback n π).obj
      ((CoefficientFibre.coefficientPushforward n iZ).obj N))) ≅
      (shriek ι).obj ((smallEtalePullback π).obj ((smallEtalePushforward iZ).obj
        ((forgetFunctor Z n).obj N))) :=
  (shriek ι).mapIso ((coefficientPullbackForgetIso n π).app _ ≪≫
    (smallEtalePullback π).mapIso ((CoefficientFibre.coefficientPushforwardForgetIso n iZ).app N))

/-- The underlying abelian sheaf of the target of the comparison. -/
def closedShriekeT (N : Sheaves Z n) :
    (forgetFunctor Xb n).obj ((CoefficientFibre.coefficientPushforward n ib).obj ((nativeShriek ιZ n).obj
      ((coefficientPullback n πZ).obj N))) ≅
      (smallEtalePushforward ib).obj ((shriek ιZ).obj ((smallEtalePullback πZ).obj
        ((forgetFunctor Z n).obj N))) :=
  (CoefficientFibre.coefficientPushforwardForgetIso n ib).app _ ≪≫
    (smallEtalePushforward ib).mapIso ((shriek ιZ).mapIso ((coefficientPullbackForgetIso n πZ).app N))

/-- The comparison with a further base change, for `ZMod n`-module sheaves. -/
def closedShriekPhiΛ (N : Sheaves Z n) :
    (nativeShriek ι n).obj ((coefficientPullback n π).obj ((CoefficientFibre.coefficientPushforward n iZ).obj N)) ⟶
      (CoefficientFibre.coefficientPushforward n ib).obj ((nativeShriek ιZ n).obj
        ((coefficientPullback n πZ).obj N)) :=
  (forgetFunctor Xb n).preimage ((closedShriekeS n ι iZ π N).hom ≫
    closedShriekPhiAb ι ib ip ιZ S1 iZ π πZ H ((forgetFunctor Z n).obj N) ≫ (closedShriekeT n ib ιZ πZ N).inv)

theorem closedShriekPhiΛ_forget (N : Sheaves Z n) :
    (forgetFunctor Xb n).map (closedShriekPhiΛ n ι ib ip ιZ S1 iZ π πZ H N) =
      (closedShriekeS n ι iZ π N).hom ≫
        closedShriekPhiAb ι ib ip ιZ S1 iZ π πZ H ((forgetFunctor Z n).obj N) ≫
        (closedShriekeT n ib ιZ πZ N).inv :=
  (forgetFunctor Xb n).map_preimage _

variable (σ : Xb ⟶ Xb) [IsIso σ] (σZ : Zb ⟶ Zb) [IsIso σZ] (hσ : σZ ≫ ib = ib ≫ σ)
  (F : Ub ⟶ Ub) (FZ : Zh ⟶ Zh) (Hι : IsPullback F ι ι σ) (HιZ : IsPullback FZ ιZ ιZ σZ)
  (H' : IsPullback FZ ip ip F) (hπ : F ≫ π = π) (hπZ : FZ ≫ πZ = πZ)

end ClosedR1Lambda

section Closed

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U Z : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (iZ : Z ⟶ U) [IsClosedImmersion iZ]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

/-- The base change of the closed immersion to the algebraic closure. -/
def closedGeomMap : geom (iZ ≫ jX ≫ c) ⟶ geom c :=
  pullback.map (iZ ≫ jX ≫ c) (toBase κ) c (toBase κ) (iZ ≫ jX) (𝟙 _) (𝟙 _)
    (by simp only [Category.comp_id, Category.assoc]) (by simp only [Category.comp_id, Category.id_comp])

theorem closedGeomMap_isPullback :
    IsPullback (closedGeomMap c jX iZ) (pullback.fst (iZ ≫ jX ≫ c) (toBase κ))
      (pullback.fst c (toBase κ)) (iZ ≫ jX) := by
  have e1 : closedGeomMap c jX iZ ≫ pullback.snd c (toBase κ) =
      pullback.snd (iZ ≫ jX ≫ c) (toBase κ) := by
    simp only [closedGeomMap, pullback.lift_snd, Category.comp_id]
  have e2 : (iZ ≫ jX) ≫ c = iZ ≫ jX ≫ c := Category.assoc _ _ _
  refine IsPullback.of_right ?_ (by simp only [closedGeomMap, pullback.lift_fst])
    (IsPullback.of_hasPullback c (toBase κ)).flip
  rw [e1, e2]
  exact (IsPullback.of_hasPullback (iZ ≫ jX ≫ c) (toBase κ)).flip

/-- The geometric closed map is a closed immersion. Registered as an instance. -/
instance closedGeomMap_isClosedImmersion [IsProper c] [IsProper (iZ ≫ jX ≫ c)] :
    IsClosedImmersion (closedGeomMap c jX iZ) := by
  haveI : IsProper ((iZ ≫ jX) ≫ c) := by rw [Category.assoc]; infer_instance
  haveI : IsProper (iZ ≫ jX) := IsProper.of_comp (iZ ≫ jX) c
  haveI : IsClosedImmersion (iZ ≫ jX) :=
    (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨inferInstance, inferInstance⟩
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (closedGeomMap_isPullback c jX iZ).flip inferInstance

theorem closedGeomMap_tauSigma :
    tauSigma p (iZ ≫ jX ≫ c) ≫ closedGeomMap c jX iZ = closedGeomMap c jX iZ ≫ tauSigma p c := by
  apply pullback.hom_ext <;> simp [tauSigma, closedGeomMap]

theorem closedGeomMap_sigma :
    inv (tauSigma p (iZ ≫ jX ≫ c)) ≫ closedGeomMap c jX iZ =
      closedGeomMap c jX iZ ≫ inv (tauSigma p c) := by
  rw [IsIso.inv_comp_eq, reassoc_of% (closedGeomMap_tauSigma p c jX iZ), IsIso.hom_inv_id,
    Category.comp_id]

variable [IsProper c] [IsProper (iZ ≫ jX ≫ c)]

/-- The pushforward of the total resolution from the closed part. -/
abbrev closedPushedTotal (P : CochainComplex (Sheaves Z n) ℤ) (m : ℤ) [P.IsStrictlyGE m] :
    CochainComplex.Plus (Sheaves (geom c) n) :=
  (CoefficientFibre.coefficientPushforward n (closedGeomMap c jX iZ)).mapCochainComplexPlus.obj
    (totalResolutionPlus n (iZ ≫ jX ≫ c) (𝟙 Z) P m)

variable (P : CochainComplex (Sheaves Z n) ℤ) (m : ℤ) [P.IsStrictlyGE m]
  [CochainComplex.IsStrictlyGE (((CoefficientFibre.coefficientPushforward n iZ).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj P) m]

/-- The pushforward of the total resolution unit. -/
abbrev closedPushedUnit :=
  (CoefficientFibre.coefficientPushforward n (closedGeomMap c jX iZ)).mapCochainComplexPlus.map
    (nativeTotalUnitPlus (geom (iZ ≫ jX ≫ c)) n (shriekPullPlus n (iZ ≫ jX ≫ c) (𝟙 Z) P m) m)

/-- The base change map for the closed part along Frobenius. -/
abbrev closedBc (K' : CochainComplex.Plus (Sheaves (geom (iZ ≫ jX ≫ c)) n)) :=
  bcPlus n (closedGeomMap c jX iZ) (inv (tauSigma p c)) (inv (tauSigma p (iZ ≫ jX ≫ c)))
    (closedGeomMap_sigma p c jX iZ) K'

/-- The Frobenius endomorphism of the pushed-forward total resolution. -/
def closedTheta :
    (coefficientPullback n (inv (tauSigma p c))).mapCochainComplexPlus.obj
      (closedPushedTotal n c jX iZ P m) ⟶ closedPushedTotal n c jX iZ P m :=
  closedBc n p c jX iZ (totalResolutionPlus n (iZ ≫ jX ≫ c) (𝟙 Z) P m) ≫
    (CoefficientFibre.coefficientPushforward n (closedGeomMap c jX iZ)).mapCochainComplexPlus.map
      (totalPullNative n p (iZ ≫ jX ≫ c) (𝟙 Z) P m)

/-- The Frobenius map of the compactly supported complex on the closed part. -/
abbrev closedBetaZ :=
  shriekPullBetaPlus n p (iZ ≫ jX ≫ c) (𝟙 Z) P m

/-- The projection of the geometric open piece of the closed part. -/
abbrev closedHatProj := compactGeometricProjection (iZ ≫ jX ≫ c) (𝟙 Z)

/-- The inclusion of the geometric open piece of the closed part. -/
abbrev closedHatIncl := compactGeometricInclusion (iZ ≫ jX ≫ c) (𝟙 Z)

theorem closedGeomMap_fst :
    closedGeomMap c jX iZ ≫ pullback.fst c (toBase κ) =
      pullback.fst (iZ ≫ jX ≫ c) (toBase κ) ≫ (iZ ≫ jX) := by
  simp only [closedGeomMap, pullback.lift_fst]

theorem closedHat_cond :
    closedHatIncl c jX iZ ≫ pullback.fst (iZ ≫ jX ≫ c) (toBase κ) = closedHatProj c jX iZ := by
  have h := (pullback.condition (f := 𝟙 Z) (g := pullback.fst (iZ ≫ jX ≫ c) (toBase κ))).symm
  rwa [Category.comp_id] at h

/-- The map from the geometric piece of the closed part to that of the open. -/
def closedLift : compactGeometricOpen (iZ ≫ jX ≫ c) (𝟙 Z) ⟶ compactGeometricOpen c jX :=
  pullback.lift (closedHatProj c jX iZ ≫ iZ) (closedHatIncl c jX iZ ≫ closedGeomMap c jX iZ) (by
    rw [Category.assoc, Category.assoc, closedGeomMap_fst, ← Category.assoc (closedHatIncl c jX iZ),
      closedHat_cond])

theorem closedLift_incl :
    closedLift c jX iZ ≫ compactGeometricInclusion c jX =
      closedHatIncl c jX iZ ≫ closedGeomMap c jX iZ := by
  simp only [closedLift, compactGeometricInclusion, pullback.lift_snd]

theorem closedLift_proj :
    closedLift c jX iZ ≫ compactGeometricProjection c jX = closedHatProj c jX iZ ≫ iZ := by
  simp only [closedLift, compactGeometricProjection, pullback.lift_fst]

theorem closedLift_isPullback :
    IsPullback (closedHatProj c jX iZ) (closedLift c jX iZ) iZ (compactGeometricProjection c jX) := by
  have t := IsPullback.of_hasPullback jX (pullback.fst c (toBase κ))
  have s : IsPullback (closedHatProj c jX iZ) (closedLift c jX iZ ≫ compactGeometricInclusion c jX)
      (iZ ≫ jX) (pullback.fst c (toBase κ)) := by
    refine (closedGeomMap_isPullback c jX iZ).flip.of_iso' (asIso (closedHatIncl c jX iZ))
      (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · rw [asIso_hom, closedHat_cond, Iso.refl_hom, Category.comp_id]
    · rw [asIso_hom, closedLift_incl, Iso.refl_hom, Category.comp_id]
    · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  exact IsPullback.of_bot s (closedLift_proj c jX iZ).symm t

/-- That map is a closed immersion. Registered as an instance. -/
instance closedLift_isClosedImmersion : IsClosedImmersion (closedLift c jX iZ) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (closedLift_isPullback c jX iZ)
    inferInstance

/-- Its composite with the inclusion is a closed immersion. Registered as an instance. -/
instance closedLift_incl_isClosedImmersion :
    IsClosedImmersion (closedLift c jX iZ ≫ compactGeometricInclusion c jX) := by
  rw [closedLift_incl]
  infer_instance

/-- The geometric inclusion of the closed part is an isomorphism. Registered as an instance. -/
instance closedShriek_hatIncl_isIso : IsIso (closedHatIncl c jX iZ) := by
  dsimp only [closedHatIncl, compactGeometricInclusion]
  infer_instance

theorem closedShriek_S1 :
    IsPullback (closedLift c jX iZ) (closedHatIncl c jX iZ) (compactGeometricInclusion c jX)
      (closedGeomMap c jX iZ) :=
  IsPullback.of_vert_isIso_mono ⟨closedLift_incl c jX iZ⟩

/-- The comparison of extensions by zero for the closed part. -/
abbrev closedShriekΦΛc (N : Sheaves Z n) :=
  closedShriekPhiΛ n (compactGeometricInclusion c jX) (closedGeomMap c jX iZ) (closedLift c jX iZ)
    (closedHatIncl c jX iZ) (closedShriek_S1 c jX iZ) iZ (compactGeometricProjection c jX)
    (closedHatProj c jX iZ) (closedLift_isPullback c jX iZ) N

end Closed

end WeilConjectures.CurveTrace.Trace


