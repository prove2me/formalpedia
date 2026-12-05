-- Prove2me | Definitions.hex_f0.hex_7d.Def_WeilConjectures_CurveTrace_TraceGodementTotalBase
-- name    : WeilConjectures_CurveTrace_TraceGodementTotalBase
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:03:57.134155+00:00
-- url     : https://prove2.me/theorems/f07d67b4-277e-5604-8d43-fffdaa776780
-- title:
--   The total model of compactly supported cohomology and its Frobenius
-- statement:
--   For $c:X\to\operatorname{Spec}\kappa$ over a finite field and an open immersion $j:U\to X$, $U_{\bar\kappa}=U\times_X X_{\bar\kappa}$ is the geometric open piece, with inclusion into $X_{\bar\kappa}$ and projection to $U$.
--   - `endPow`: powers of an endomorphism; `shriekPullComplex`: a complex on $U$ pulled back to $U_{\bar\kappa}$; `totalModel`: global sections of the total Godement resolution of its extension by zero to $X_{\bar\kappa}$, a complex of $\mathbb Z/n$-modules; `compactSectionsComplexIso`, `totalResolutionIso`, `totalModelIso`, `compactSectionsTotalIso`, `shriekPullResolutionIso`: it computes $R\Gamma_c(U_{\bar\kappa},P)$.
--   - `shriekPullPlus`, `totalResolutionPlus`: the extended complex and its total resolution, bounded below and computing derived sections, also after pullback (instances).
--   - For an automorphism $\sigma$: `godementBaseChangeNat`, `sheafTotalPull`, `sheafTotalAction`, `nativeTotalAction`: the action on total resolutions.
--   - Frobenius: `totalFrobBeta`, `shriekPullBeta`, `shriekPullBetaPlus`, `shriekPullBetaAb`, `totalPullNative`: the Frobenius maps on the extended complex and its resolution; `TotalPullUnitCompat`, `totalStrictMap`: the compatibility with the augmentation and the induced chain map on the total model.
--
--   **Formalization Note.** Two declarations of this bundle carry a local limit `set_option maxHeartbeats 400000 in`.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.9: Godement resolution of a complex, the simple complex associated with the double complex $C^*L$, p. 214 of the PDF. Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Definition 3.4 (tag 03SQ): the geometric Frobenius $\pi_X$ and its base change to $X_{\bar k}$, p. 3. Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG): for $X$ separated of finite type and of dimension $\le1$ over a finite field $k$, $\Lambda$ finite of order prime to $|k|$ and $K\in D_{ctf}(X,\Lambda)$, $\mathrm{Tr}(\pi_X^*|R\Gamma_c(X_{\bar k},K))=\sum_{x\in X(k)}\mathrm{Tr}(\pi_x|K_{\bar x})$, p. 19. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_19.hex_0e.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeOriginalComparison
import Definitions.hex_76.hex_8a.Def_WeilConjectures_CurveTrace_TraceGodement

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The total model of compactly supported cohomology and its Frobenius -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The power of an endomorphism. -/
def endPow {C : Type*} [Category C] {A : C} (f : End A) (r : ℕ) : End A := f ^ r

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

/-- Passing to complexes killed by `n` preserves zero morphisms. Registered as an instance. -/
instance toStrictComplex_preservesZero (Y : Scheme.{0}) :
    (toStrictComplex Y n).PreservesZeroMorphisms :=
  ⟨fun A B ↦ (killedProperty Y n).ι.map_injective (by
    rw [Functor.map_zero])⟩

/-- A complex on the open pulled back to its geometric piece. -/
abbrev shriekPullComplex :
    CochainComplex (Sheaves U n) ℤ ⥤ CochainComplex (Sheaves (geom c) n) ℤ :=
  (coefficientPullback n (compactGeometricProjection c j)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    (nativeShriek (compactGeometricInclusion c j) n).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Global sections of the total Godement resolution of the extended complex. -/
abbrev totalModel : CochainComplex (Sheaves U n) ℤ ⥤ CochainComplex (ModuleCat.{1} (ZMod n)) ℤ :=
  shriekPullComplex n c j ⋙ toStrictComplex (geom c) n ⋙ totalFunctor (geom c) n

/-- The pulled-back complex stays bounded below. Registered as an instance. -/
instance shriekPullComplex_strictlyGE (P : CochainComplex (Sheaves U n) ℤ) (m : ℤ)
    [P.IsStrictlyGE m] : ((shriekPullComplex n c j).obj P).IsStrictlyGE m := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro q hq
  exact (nativeShriek (compactGeometricInclusion c j) n).map_isZero
    ((coefficientPullback n (compactGeometricProjection c j)).map_isZero
      (CochainComplex.isZero_of_isStrictlyGE P m q hq))

/-- Compactly supported cohomology computed on the extended complex. -/
def compactSectionsComplexIso (P : CochainComplex (Sheaves U n) ℤ) (m : ℤ) [P.IsStrictlyGE m] :
    (nativeDerivedCompactSections (compactGeometricInclusion c j) n).obj
        ((exactDerivedPlusFunctor (coefficientPullback n (compactGeometricProjection c j))).obj
          (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩)) ≅
      (nativeDerivedGlobalSections (geom c) n).obj (DerivedCategory.Plus.Q.obj
        ((nativeShriek (compactGeometricInclusion c j) n).mapCochainComplexPlus.obj
          ((coefficientPullback n (compactGeometricProjection c j)).mapCochainComplexPlus.obj
            ⟨P, m, inferInstance⟩))) :=
  (nativeDerivedGlobalSections (geom c) n).mapIso
    ((nativeDerivedShriekPlus (compactGeometricInclusion c j) n).mapIso
        (exactDerivedPlusOnComplexIso (coefficientPullback n (compactGeometricProjection c j))
          ⟨P, m, inferInstance⟩) ≪≫
      exactDerivedPlusOnComplexIso (nativeShriek (compactGeometricInclusion c j) n)
        ((coefficientPullback n (compactGeometricProjection c j)).mapCochainComplexPlus.obj
          ⟨P, m, inferInstance⟩))

section OnComplexGeneric

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

end OnComplexGeneric

section TotalPull

variable {Y : Scheme.{0}} (σ : Y ⟶ Y) [IsIso σ]

/-- Pullback along an automorphism on Godement resolutions. -/
def godementBaseChangeNat :
    normalizedSheafFunctor Y ⋙ (smallEtalePullback σ).mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      smallEtalePullback σ ⋙ normalizedSheafFunctor Y where
  app F := (mapExtendIso (smallEtalePullback σ) (Godement.Normalized.complex Y F)).hom ≫
    HomologicalComplex.extendMap (Godement.normalizedComplexBaseChange σ F)
      ComplexShape.embeddingUpNat
  naturality F H a := by
    simp only [Functor.comp_map, normalizedSheafFunctor, ComplexShape.Embedding.extendFunctor_map]
    rw [reassoc_of% (mapExtendIso_naturality (K := Godement.Normalized.complex Y F)
      (L := Godement.Normalized.complex Y H) (smallEtalePullback σ)
      ((Godement.Normalized.complexFunctor Y).map a))]
    simp only [Category.assoc, ← HomologicalComplex.extendMap_comp,
      Godement.normalizedComplexBaseChange_naturality]

/-- Pullback along an automorphism on total Godement resolutions. -/
def sheafTotalPull (K : CochainComplex (SmallEtaleAbelianSheaf Y) ℤ) (a : ℤ) [K.IsStrictlyGE a] :
    ((smallEtalePullback σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (sheafTotalResolution Y K) ⟶
      sheafTotalResolution Y
        (((smallEtalePullback σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  (ResolutionChart.TotalFiniteFunctor.totalFunctorIso (smallEtalePullback σ)
      ((sheafBicomplexFunctor Y).obj K) a 0 (sheafBicomplex_vanish Y K a)).hom ≫
    HomologicalComplex₂.total.map ((NatTrans.mapHomologicalComplex (godementBaseChangeNat σ)
      (ComplexShape.up ℤ)).app K) (ComplexShape.up ℤ)

/-- The action of a Frobenius-type map on the total Godement resolution. -/
def sheafTotalAction (K : CochainComplex (SmallEtaleAbelianSheaf Y) ℤ) (a : ℤ) [K.IsStrictlyGE a]
    (β : ((smallEtalePullback σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ K) :
    ((smallEtalePullback σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (sheafTotalResolution Y K) ⟶ sheafTotalResolution Y K :=
  sheafTotalPull σ K a ≫
    HomologicalComplex₂.total.map ((sheafBicomplexFunctor Y).map β) (ComplexShape.up ℤ)

/-- The same action on `ZMod n`-module total complexes. -/
def nativeTotalAction (Kc : CoefficientComplex.Category Y n) (a : ℤ) [Kc.obj.IsStrictlyGE a]
    (β : ((smallEtalePullback σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj Kc.obj ⟶ Kc.obj) :
    ((coefficientPullback n σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (nativeSheafTotal Y n Kc) ⟶ nativeSheafTotal Y n Kc :=
  ((forgetFunctor Y n).mapHomologicalComplex (ComplexShape.up ℤ)).preimage
    ((pullForgetHC n σ (nativeSheafTotal Y n Kc)).hom ≫
      ((smallEtalePullback σ).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (nativeSheafTotalForgetIso Y n Kc).hom ≫
      sheafTotalAction σ Kc.obj a β ≫ (nativeSheafTotalForgetIso Y n Kc).inv)

end TotalPull

section FrobTotal

open CategoryTheory.Abelian

/-- The extension by zero of the pulled-back complex. -/
abbrev shriekPullPlus (P : CochainComplex (Sheaves U n) ℤ) (m : ℤ) [P.IsStrictlyGE m] :
    CochainComplex.Plus (Sheaves (geom c) n) :=
  (nativeShriek (compactGeometricInclusion c j) n).mapCochainComplexPlus.obj
    ((coefficientPullback n (compactGeometricProjection c j)).mapCochainComplexPlus.obj
      ⟨P, m, inferInstance⟩)

/-- The extended complex is bounded below. Registered as an instance. -/
instance shriekPullPlus_strictlyGE (P : CochainComplex (Sheaves U n) ℤ) (m : ℤ)
    [P.IsStrictlyGE m] : (shriekPullPlus n c j P m).obj.IsStrictlyGE m :=
  shriekPullComplex_strictlyGE n c j P m

/-- The total Godement resolution of the extended complex. -/
abbrev totalResolutionPlus (P : CochainComplex (Sheaves U n) ℤ) (m : ℤ) [P.IsStrictlyGE m] :
    CochainComplex.Plus (Sheaves (geom c) n) :=
  nativeSheafTotalPlus (geom c) n ((toStrictComplex (geom c) n).obj (shriekPullPlus n c j P m).obj) m

/-- The total resolution is bounded below. Registered as an instance. -/
instance totalResolutionPlus_strictlyGE (P : CochainComplex (Sheaves U n) ℤ) (m : ℤ)
    [P.IsStrictlyGE m] : (totalResolutionPlus n c j P m).obj.IsStrictlyGE m :=
  nativeSheafTotal_strictlyGE (geom c) n _ m

/-- The total resolution computes derived sections. Registered as an instance. -/
instance totalResolutionPlus_unit_isIso (P : CochainComplex (Sheaves U n) ℤ) (m : ℤ)
    [P.IsStrictlyGE m] :
    IsIso ((nativeSections (geom c) n).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj (totalResolutionPlus n c j P m))) :=
  nativeSheafTotal_derivedUnit_isIso (geom c) n _ m

/-- Its Frobenius pullback computes derived sections. Registered as an instance. -/
instance totalResolutionPull_unit_isIso (P : CochainComplex (Sheaves U n) ℤ) (m : ℤ)
    [P.IsStrictlyGE m] :
    IsIso ((nativeSections (geom c) n).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj
        ((coefficientPullback n (inv (tauSigma p c))).mapCochainComplexPlus.obj
          (totalResolutionPlus n c j P m)))) := by
  letI : ((coefficientPullback n (inv (tauSigma p c))).mapCochainComplexPlus.obj
      (totalResolutionPlus n c j P m)).obj.IsStrictlyGE m := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro q hq
    exact (coefficientPullback n (inv (tauSigma p c))).map_isZero
      (CochainComplex.isZero_of_isStrictlyGE (totalResolutionPlus n c j P m).obj m q hq)
  refine nativeSections_unit_isIso_of_underlying_acyclic (geom c) n _ m fun q ↦ ?_
  exact isExtAcyclic_of_iso ((coefficientPullbackForgetIso n (inv (tauSigma p c))).app _).symm
    (Godement.pullback_extAcyclic (inv (tauSigma p c))
      (nativeSheafTotal_underlying_acyclic (geom c) n _ m q))

/-- The derived extension of the pulled-back complex. -/
def shriekPullResolutionIso (P : CochainComplex (Sheaves U n) ℤ) (m : ℤ) [P.IsStrictlyGE m] :
    (nativeDerivedShriekPlus (compactGeometricInclusion c j) n).obj
        ((exactDerivedPlusFunctor (coefficientPullback n (compactGeometricProjection c j))).obj
          (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩)) ≅
      DerivedCategory.Plus.Q.obj (shriekPullPlus n c j P m) :=
  (nativeDerivedShriekPlus (compactGeometricInclusion c j) n).mapIso
      (exactDerivedPlusOnComplexIso (coefficientPullback n (compactGeometricProjection c j))
        ⟨P, m, inferInstance⟩) ≪≫
    exactDerivedPlusOnComplexIso (nativeShriek (compactGeometricInclusion c j) n)
      ((coefficientPullback n (compactGeometricProjection c j)).mapCochainComplexPlus.obj
        ⟨P, m, inferInstance⟩)

/-- The derived extension identified with its total resolution. -/
def totalResolutionIso (P : CochainComplex (Sheaves U n) ℤ) (m : ℤ) [P.IsStrictlyGE m] :
    (nativeDerivedShriekPlus (compactGeometricInclusion c j) n).obj
        ((exactDerivedPlusFunctor (coefficientPullback n (compactGeometricProjection c j))).obj
          (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩)) ≅
      DerivedCategory.Plus.Q.obj (totalResolutionPlus n c j P m) :=
  shriekPullResolutionIso n c j P m ≪≫
    nativeTotalUnitDerivedIso (geom c) n (shriekPullPlus n c j P m) m

set_option maxHeartbeats 400000 in

/-- Global sections of the total resolution as the total model. -/
def totalModelIso (P : CochainComplex (Sheaves U n) ℤ) (m : ℤ) [P.IsStrictlyGE m] :
    ((nativeSections (geom c) n).mapCochainComplexPlus.obj (totalResolutionPlus n c j P m)).obj ≅
      (totalModel n c j).obj P :=
  nativeResolvedSectionsIso (geom c) n
    ((toStrictComplex (geom c) n).obj (shriekPullPlus n c j P m).obj) m

set_option maxHeartbeats 400000 in

/-- Compactly supported cohomology as the total model. -/
def compactSectionsTotalIso (P : CochainComplex (Sheaves U n) ℤ) (m : ℤ) [P.IsStrictlyGE m] :
    compactSections n c j (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩) ≅
      DerivedCategory.Q.obj ((totalModel n c j).obj P) :=
  DerivedCategory.Plus.ι.mapIso (acyclicVia n (totalResolutionIso n c j P m) ≪≫
      DerivedCategory.Plus.Qh.mapIso (functorHomotopyPlusIso (nativeSections (geom c) n)
        (totalResolutionPlus n c j P m))) ≪≫
    (DerivedCategory.quotientCompQhIso (ModuleCat.{1} (ZMod n))).app
      ((nativeSections (geom c) n).mapCochainComplexPlus.obj (totalResolutionPlus n c j P m)).obj ≪≫
    DerivedCategory.Q.mapIso (totalModelIso n c j P m)

/-- The Frobenius map on the derived extension. -/
def totalFrobBeta (P : CochainComplex (Sheaves U n) ℤ) (m : ℤ) [P.IsStrictlyGE m] :
    (exactDerivedPlusFunctor (coefficientPullback n (inv (tauSigma p c)))).obj
        ((nativeDerivedShriekPlus (compactGeometricInclusion c j) n).obj
          ((exactDerivedPlusFunctor (coefficientPullback n (compactGeometricProjection c j))).obj
            (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩))) ⟶
      (nativeDerivedShriekPlus (compactGeometricInclusion c j) n).obj
        ((exactDerivedPlusFunctor (coefficientPullback n (compactGeometricProjection c j))).obj
          (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩)) :=
  (nativeShriekPullbackPlusIso n (compactGeometricInclusion c j) (inv (tauSigma p c))
      (compactGeometricFrobenius p c j).hom (compactGeometricInclusion c j)
      (compactGeometricFrobenius_cartesian p c j)).hom.app _ ≫
    (nativeDerivedShriekPlus (compactGeometricInclusion c j) n).map
      ((compactCoefficientFrobeniusPlusIso n p c j).hom.app
        (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩))

/-- The Frobenius map on the extended sheaves. -/
def shriekPullBeta :
    (coefficientPullback n (compactGeometricProjection c j) ⋙
        nativeShriek (compactGeometricInclusion c j) n) ⋙
        coefficientPullback n (inv (tauSigma p c)) ⟶
      coefficientPullback n (compactGeometricProjection c j) ⋙
        nativeShriek (compactGeometricInclusion c j) n :=
  (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (coefficientPullback n (compactGeometricProjection c j))
      (nativeShriekPullbackIso n (compactGeometricInclusion c j) (inv (tauSigma p c))
        (compactGeometricFrobenius p c j).hom (compactGeometricInclusion c j)
        (compactGeometricFrobenius_cartesian p c j)).hom ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (coefficientDescentIso n (compactGeometricProjection c j)
      (compactGeometricFrobenius p c j).hom (compactGeometricFrobenius_projection p c j)).hom
      (nativeShriek (compactGeometricInclusion c j) n)

lemma shriekPullBeta_app (Z : Sheaves U n) :
    (shriekPullBeta n p c j).app Z =
      (nativeShriekPullbackIso n (compactGeometricInclusion c j) (inv (tauSigma p c))
        (compactGeometricFrobenius p c j).hom (compactGeometricInclusion c j)
        (compactGeometricFrobenius_cartesian p c j)).hom.app
          ((coefficientPullback n (compactGeometricProjection c j)).obj Z) ≫
      (nativeShriek (compactGeometricInclusion c j) n).map
        ((coefficientDescentIso n (compactGeometricProjection c j)
          (compactGeometricFrobenius p c j).hom (compactGeometricFrobenius_projection p c j)).hom.app Z) := by
  simp only [shriekPullBeta, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Category.id_comp]

/-- Compatibility of a chain-level Frobenius with the augmentation. -/
def TotalPullUnitCompat (P : CochainComplex (Sheaves U n) ℤ) (m : ℤ) [P.IsStrictlyGE m]
    (θ : (coefficientPullback n (inv (tauSigma p c))).mapCochainComplexPlus.obj
      (totalResolutionPlus n c j P m) ⟶ totalResolutionPlus n c j P m) : Prop :=
  ((coefficientPullback n (inv (tauSigma p c))).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (nativeTotalUnit (geom c) n (shriekPullPlus n c j P m).obj) ≫ θ.hom =
    (NatTrans.mapHomologicalComplex (shriekPullBeta n p c j) (ComplexShape.up ℤ)).app P ≫
      nativeTotalUnit (geom c) n (shriekPullPlus n c j P m).obj

/-- The chain map induced on the total model by a chain-level Frobenius. -/
abbrev totalStrictMap (P : CochainComplex (Sheaves U n) ℤ) (m : ℤ) [P.IsStrictlyGE m]
    (θ : (coefficientPullback n (inv (tauSigma p c))).mapCochainComplexPlus.obj
      (totalResolutionPlus n c j P m) ⟶ totalResolutionPlus n c j P m) :=
  strictPullbackMap (nativeSections (geom c) n) (coefficientPullback n (inv (tauSigma p c)))
    (nativeSections (geom c) n) (nativeSectionsPullbackIso n (inv (tauSigma p c))).hom
    (totalResolutionPlus n c j P m) _ _ (Iso.refl _) θ

/-- The Frobenius map on the extended bounded-below complex. -/
def shriekPullBetaPlus (P : CochainComplex (Sheaves U n) ℤ) (m : ℤ) [P.IsStrictlyGE m] :
    (coefficientPullback n (inv (tauSigma p c))).mapCochainComplexPlus.obj (shriekPullPlus n c j P m) ⟶
      shriekPullPlus n c j P m :=
  ObjectProperty.homMk
    ((NatTrans.mapHomologicalComplex (shriekPullBeta n p c j) (ComplexShape.up ℤ)).app P)

/-- The Frobenius map on underlying abelian complexes. -/
def shriekPullBetaAb (P : CochainComplex (Sheaves U n) ℤ) (m : ℤ) [P.IsStrictlyGE m] :
    ((smallEtalePullback (inv (tauSigma p c))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((toStrictComplex (geom c) n).obj (shriekPullPlus n c j P m).obj).obj ⟶
      ((toStrictComplex (geom c) n).obj (shriekPullPlus n c j P m).obj).obj :=
  (pullForgetHC n (inv (tauSigma p c)) (shriekPullPlus n c j P m).obj).inv ≫
    ((forgetFunctor (geom c) n).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (shriekPullBetaPlus n p c j P m).hom

/-- The Frobenius map on the total resolution. -/
def totalPullNative (P : CochainComplex (Sheaves U n) ℤ) (m : ℤ) [P.IsStrictlyGE m] :
    (coefficientPullback n (inv (tauSigma p c))).mapCochainComplexPlus.obj
      (totalResolutionPlus n c j P m) ⟶ totalResolutionPlus n c j P m :=
  ObjectProperty.homMk (nativeTotalAction n (inv (tauSigma p c))
    ((toStrictComplex (geom c) n).obj (shriekPullPlus n c j P m).obj) m
    (shriekPullBetaAb n p c j P m))

end FrobTotal

end WeilConjectures.CurveTrace.Trace


