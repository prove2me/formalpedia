-- Prove2me | Definitions.hex_92.hex_c9.Def_WeilConjectures_CurveTrace_TracePullbackCoh
-- name    : WeilConjectures_CurveTrace_TracePullbackCoh
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:06:49.24782+00:00
-- url     : https://prove2.me/theorems/92c9ab90-fe38-51c6-8c49-d9e69f149111
-- title:
--   Extension by zero along nested opens and its Frobenius compatibility
-- statement:
--   - `descIso π F h`: for $F$ with $\pi\circ F=\pi$, $F^{*}\pi^{*}\cong\pi^{*}$.
--   - Given a cartesian square $U'\leftarrow\bar U'\to\bar U\to U$ with opens $j'$, $\iota$ and an open $i_U:\bar U\to\bar X$: `Φab`: $i_{U!}\pi_U^{*}j'_!\to(i_U\iota)_!\pi'^{*}$; `cohL`, `cohR`: its two composites with $\sigma^{*}$.
--   - `ΦΛ`, `ΦΛ'`: the same for sheaves of $\mathbb Z/n$-modules, isomorphisms (instances) and natural.
--   - `openΦ`, `openStrictIso`: for the trace formula, the extended complex of $j'_!L$ through $U$ is that of $L$ through $U'$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.5 (tag 03S6): extension by zero commutes with base change, p. 115. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fc.hex_0b.Def_WeilConjectures_CurveTrace_TraceCompactFrobeniusTransport
import Definitions.hex_ee.hex_83.Def_WeilConjectures_Etale_FunctorialitySections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero along nested opens and its Frobenius compatibility -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.PullbackCoh

open ParallelComponents.Pasting

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


section Basic

/-- Pullback along a self-map over the base. -/
def descIso {X Y : Scheme.{0}} (π : Y ⟶ X) (F : Y ⟶ Y) (h : F ≫ π = π) :
    smallEtalePullback π ⋙ smallEtalePullback F ≅ smallEtalePullback π :=
  (smallEtalePullbackComp F π).symm ≪≫ eqToIso (congrArg smallEtalePullback h)

end Basic

section Setting

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U) [IsOpenImmersion j'] (πU : Ub ⟶ U) (π' : Ub' ⟶ U')
  (ι : Ub' ⟶ Ub) [IsOpenImmersion ι] (H₁ : IsPullback π' ι j' πU)
  (iU : Ub ⟶ Xb) [IsOpenImmersion iU]
  (σ : Xb ⟶ Xb) (FU : Ub ⟶ Ub) (F' : Ub' ⟶ Ub')
  (HU : IsPullback FU iU iU σ) (H' : IsPullback F' (ι ≫ iU) (ι ≫ iU) σ)
  (hU : FU ≫ πU = πU) (h' : F' ≫ π' = π')

/-- The comparison of extensions by zero along nested opens, for abelian sheaves. -/
def Φab : (shriek j' ⋙ smallEtalePullback πU) ⋙ shriek iU ⟶
    smallEtalePullback π' ⋙ shriek (ι ≫ iU) :=
  Functor.whiskerRight (shriekCartesianIso j' πU π' ι H₁).hom (shriek iU) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (smallEtalePullback π') (shriekCompIso ι iU).inv

/-- One composite of the comparison with the Frobenius pullback. -/
def cohL : ((shriek j' ⋙ smallEtalePullback πU) ⋙ shriek iU) ⋙ smallEtalePullback σ ⟶
    smallEtalePullback π' ⋙ shriek (ι ≫ iU) :=
  Functor.whiskerRight (Φab j' πU π' ι H₁ iU) (smallEtalePullback σ) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (smallEtalePullback π') (shriekCartesianIso (ι ≫ iU) σ F' (ι ≫ iU) H').hom ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (descIso π' F' h').hom (shriek (ι ≫ iU))

/-- The other composite of the comparison with the Frobenius pullback. -/
def cohR : ((shriek j' ⋙ smallEtalePullback πU) ⋙ shriek iU) ⋙ smallEtalePullback σ ⟶
    smallEtalePullback π' ⋙ shriek (ι ≫ iU) :=
  (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (shriek j' ⋙ smallEtalePullback πU) (shriekCartesianIso iU σ FU iU HU).hom ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight ((Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (shriek j') (descIso πU FU hU).hom) (shriek iU) ≫
    Φab j' πU π' ι H₁ iU

end Setting

section Setting2

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U) [IsOpenImmersion j'] (πU : Ub ⟶ U) (π' : Ub' ⟶ U')
  (ι : Ub' ⟶ Ub) [IsOpenImmersion ι] (H₁ : IsPullback π' ι j' πU)
  (iU : Ub ⟶ Xb) [IsOpenImmersion iU]
  (σ : Xb ⟶ Xb) (FU : Ub ⟶ Ub) (F' : Ub' ⟶ Ub')
  (HU : IsPullback FU iU iU σ) (H' : IsPullback F' (ι ≫ iU) (ι ≫ iU) σ)
  (hU : FU ≫ πU = πU) (h' : F' ≫ π' = π')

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

theorem forget_pullback_map {X Y : Scheme.{0}} (f : Y ⟶ X) {A B : Sheaves X n} (x : A ⟶ B) :
    (forgetFunctor Y n).map ((coefficientPullback n f).map x) =
      (coefficientPullbackForgetIso n f).hom.app A ≫
        (smallEtalePullback f).map ((forgetFunctor X n).map x) ≫
        (coefficientPullbackForgetIso n f).inv.app B := by
  have h := (coefficientPullbackForgetIso n f).hom.naturality x
  simp only [Functor.comp_map] at h
  rw [← reassoc_of% h, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

section PhiLambda

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U) [IsOpenImmersion j'] (πU : Ub ⟶ U) (π' : Ub' ⟶ U')
  (ι : Ub' ⟶ Ub) [IsOpenImmersion ι] (H₁ : IsPullback π' ι j' πU)
  (iU : Ub ⟶ Xb) [IsOpenImmersion iU]

/-- The comparison of extensions by zero for `ZMod n`-module sheaves. -/
def ΦΛ (N : Sheaves U' n) :
    (nativeShriek iU n).obj ((coefficientPullback n πU).obj ((nativeShriek j' n).obj N)) ⟶
      (nativeShriek (ι ≫ iU) n).obj ((coefficientPullback n π').obj N) :=
  (forgetFunctor Xb n).preimage
    ((shriek iU).map ((coefficientPullbackForgetIso n πU).hom.app ((nativeShriek j' n).obj N)) ≫
      (Φab j' πU π' ι H₁ iU).app ((forgetFunctor U' n).obj N) ≫
      (shriek (ι ≫ iU)).map ((coefficientPullbackForgetIso n π').inv.app N))

theorem ΦΛ_forget (N : Sheaves U' n) :
    (forgetFunctor Xb n).map (ΦΛ n j' πU π' ι H₁ iU N) =
      (shriek iU).map ((coefficientPullbackForgetIso n πU).hom.app ((nativeShriek j' n).obj N)) ≫
        (Φab j' πU π' ι H₁ iU).app ((forgetFunctor U' n).obj N) ≫
        (shriek (ι ≫ iU)).map ((coefficientPullbackForgetIso n π').inv.app N) :=
  (forgetFunctor Xb n).map_preimage _

end PhiLambda

theorem fmap_inv_hom_assoc {C D E : Type*} [Category C] [Category D] [Category E]
    {F G : C ⥤ D} (H : D ⥤ E) (e : F ≅ G) (X : C) {Z : E} (h : H.obj (G.obj X) ⟶ Z) :
    H.map (e.inv.app X) ≫ H.map (e.hom.app X) ≫ h = h := by
  rw [← H.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

theorem fmap2_inv_hom_assoc {C D E B : Type*} [Category C] [Category D] [Category E] [Category B]
    {F G : C ⥤ D} (K : D ⥤ E) (H : E ⥤ B) (e : F ≅ G) (X : C) {Z : B}
    (h : H.obj (K.obj (G.obj X)) ⟶ Z) :
    H.map (K.map (e.inv.app X)) ≫ H.map (K.map (e.hom.app X)) ≫ h = h := by
  rw [← H.map_comp_assoc, ← K.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

section PhiLambdaCoh

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U) [IsOpenImmersion j'] (πU : Ub ⟶ U) (π' : Ub' ⟶ U')
  (ι : Ub' ⟶ Ub) [IsOpenImmersion ι] (H₁ : IsPullback π' ι j' πU)
  (iU : Ub ⟶ Xb) [IsOpenImmersion iU]
  (σ : Xb ⟶ Xb) (FU : Ub ⟶ Ub) (F' : Ub' ⟶ Ub')
  (HU : IsPullback FU iU iU σ) (H' : IsPullback F' (ι ≫ iU) (ι ≫ iU) σ)
  (hU : FU ≫ πU = πU) (h' : F' ≫ π' = π')

end PhiLambdaCoh

end LambdaForget

section PhiLambdaGen

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

variable (n : ℕ) {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U) [IsOpenImmersion j'] (πU : Ub ⟶ U) (π' : Ub' ⟶ U')
  (ι : Ub' ⟶ Ub) [IsOpenImmersion ι] (H₁ : IsPullback π' ι j' πU)
  (iU : Ub ⟶ Xb) [IsOpenImmersion iU]

theorem ΦΛ_naturality {N N' : Sheaves U' n} (u : N ⟶ N') :
    (nativeShriek iU n).map ((coefficientPullback n πU).map ((nativeShriek j' n).map u)) ≫
        ΦΛ n j' πU π' ι H₁ iU N' =
      ΦΛ n j' πU π' ι H₁ iU N ≫ (nativeShriek (ι ≫ iU) n).map ((coefficientPullback n π').map u) := by
  apply (forgetFunctor Xb n).map_injective
  have nat := (Φab j' πU π' ι H₁ iU).naturality ((forgetFunctor U' n).map u)
  simp only [Functor.comp_map, Functor.comp_obj] at nat
  simp only [Functor.map_comp, nativeShriek_forget_map, forget_pullback_map, ΦΛ_forget,
    Category.assoc, Functor.comp_obj]
  simp only [fmap_inv_hom_assoc]
  rw [reassoc_of% nat]

/-- That comparison is an isomorphism. Registered as an instance. -/
instance ΦΛ_isIso (N : Sheaves U' n) : IsIso (ΦΛ n j' πU π' ι H₁ iU N) := by
  have : IsIso ((Φab j' πU π' ι H₁ iU).app ((forgetFunctor U' n).obj N)) := by
    dsimp only [Φab]
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
      Functor.whiskerLeft_app]
    infer_instance
  have : IsIso ((forgetFunctor Xb n).map (ΦΛ n j' πU π' ι H₁ iU N)) := by
    rw [ΦΛ_forget]
    infer_instance
  exact isIso_of_reflects_iso _ (forgetFunctor Xb n)

variable (iU' : Ub' ⟶ Xb) [IsOpenImmersion iU'] (hι : ι ≫ iU = iU')

include hι in
theorem nativeShriek_obj_congr (M : Sheaves Ub' n) :
    (nativeShriek (ι ≫ iU) n).obj M = (nativeShriek iU' n).obj M := by
  subst hι
  rfl

/-- The comparison with a prescribed composite open immersion. -/
def ΦΛ' (N : Sheaves U' n) :
    (nativeShriek iU n).obj ((coefficientPullback n πU).obj ((nativeShriek j' n).obj N)) ⟶
      (nativeShriek iU' n).obj ((coefficientPullback n π').obj N) :=
  ΦΛ n j' πU π' ι H₁ iU N ≫ eqToHom (nativeShriek_obj_congr n ι iU iU' hι _)

/-- That comparison is an isomorphism. Registered as an instance. -/
instance ΦΛ'_isIso (N : Sheaves U' n) : IsIso (ΦΛ' n j' πU π' ι H₁ iU iU' hι N) := by
  dsimp only [ΦΛ']
  infer_instance

theorem ΦΛ'_naturality {N N' : Sheaves U' n} (u : N ⟶ N') :
    (nativeShriek iU n).map ((coefficientPullback n πU).map ((nativeShriek j' n).map u)) ≫
        ΦΛ' n j' πU π' ι H₁ iU iU' hι N' =
      ΦΛ' n j' πU π' ι H₁ iU iU' hι N ≫ (nativeShriek iU' n).map ((coefficientPullback n π').map u) := by
  subst hι
  simp only [ΦΛ', eqToHom_refl, Category.comp_id]
  exact ΦΛ_naturality n j' πU π' ι H₁ iU u

end PhiLambdaGen

section OpenSide

open WeilConjectures.CurveTrace.Trace CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U U' : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (j' : U' ⟶ U) [IsOpenImmersion j']

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

/-- The comparison for the geometric open pieces. -/
abbrev openΦ (N : Sheaves U' n) :=
  ΦΛ' n j' (compactGeometricProjection c jX) (compactGeometricProjection c (j' ≫ jX))
    (compactGeometricOpenMap c jX j') (compactGeometricOpenMap_isPullback c jX j').flip
    (compactGeometricInclusion c jX) (compactGeometricInclusion c (j' ≫ jX))
    (compactGeometricOpenMap_inclusion c jX j') N

variable (L : CochainComplex (Sheaves U' n) ℤ) (m : ℤ) [L.IsStrictlyGE m]
  [CochainComplex.IsStrictlyGE (((nativeShriek j' n).mapHomologicalComplex (ComplexShape.up ℤ)).obj L) m]

/-- The extended complex of an extension by zero from a smaller open. -/
def openStrictIso :
    shriekPullPlus n c jX (((nativeShriek j' n).mapHomologicalComplex (ComplexShape.up ℤ)).obj L) m ≅
      shriekPullPlus n c (j' ≫ jX) L m :=
  (CochainComplex.Plus.fullyFaithfulι _).preimageIso
    (HomologicalComplex.Hom.isoOfComponents (fun q => asIso (openΦ n c jX j' (L.X q)))
      (fun q q' _ => (ΦΛ'_naturality n j' (compactGeometricProjection c jX)
        (compactGeometricProjection c (j' ≫ jX)) (compactGeometricOpenMap c jX j')
        (compactGeometricOpenMap_isPullback c jX j').flip (compactGeometricInclusion c jX)
        (compactGeometricInclusion c (j' ≫ jX)) (compactGeometricOpenMap_inclusion c jX j')
        (L.d q q')).symm))

end OpenSide

end WeilConjectures.CurveTrace.PullbackCoh


