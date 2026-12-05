-- Prove2me | Definitions.hex_6b.hex_74.Def_WeilConjectures_TraceFormula_AdditivityCompactDerived
-- name    : WeilConjectures_TraceFormula_AdditivityCompactDerived
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:10:06.88659+00:00
-- url     : https://prove2.me/theorems/6b74482a-b2cc-5fff-821e-6767b25d9022
-- title:
--   Derived pushforward of a sheaf without higher direct images, and extension by zero on single complexes
-- statement:
--   Let $f:Y\to X$ be a morphism of schemes and $G$ an abelian sheaf on the small étale site of $Y$.
--   - `pushResolutionOfVanish`: if $R^{n+1}f_*G=0$ for all $n$, the pushforward of an injective resolution of $G$ is an injective resolution of $f_*G$.
--   - `derivedPushSingleIso`: under the same vanishing, $Rf_*$ of the complex $G[0]$ (in the bounded-below derived category) is isomorphic to $(f_*G)[0]$.
--   - `singleMapIso`: an isomorphism of sheaves induces an isomorphism of the associated single complexes.
--   - `extPlusSingleIso`: for a locally closed $W\subset X$ (`LocClosed`), the derived extension by zero of $H[0]$ is $(\mathrm{extZero}\,H)[0]$.
--
--   **Formalization Note.** The pushforward $f_*$ is registered as preserving finite limits (it is a right adjoint).
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 14.6 (tag 0733), p. 23 (if $R^qf_*F=0$ for $q>0$ then $H^p(C,F)=H^p(D,f_*F)$). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_f5.hex_4b.Def_WeilConjectures_TraceFormula_AdditivityCompactProj

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Derived pushforward of a sheaf without higher direct images, and extension by zero on single complexes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

section Push

variable {X Y : Scheme.{0}} (f : Y ⟶ X)

/-- The étale pushforward along a morphism preserves finite limits (it is a right adjoint). Registered as an instance. -/
instance instPreservesFiniteLimitsSmallEtaleAbelianSheafSmallEtalePushforward_2 : PreservesFiniteLimits (smallEtalePushforward f) :=
  have : (smallEtalePushforward f).IsRightAdjoint :=
    (smallEtalePullbackPushforwardAdjunction f).isRightAdjoint
  inferInstance

/-- Pushforward of an injective resolution of `G`, an injective resolution of `f_* G` when all higher direct images of `G` vanish. -/
def pushResolutionOfVanish {G : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution G)
    (hvan : ∀ n : ℕ, IsZero ((higherDirectImage f (n + 1)).obj G)) :
    InjectiveResolution ((smallEtalePushforward f).obj G) where
  cocomplex := ((smallEtalePushforward f).mapHomologicalComplex _).obj R.cocomplex
  injective n := injective_pushforward f (R.cocomplex.X n)
  ι := (HomologicalComplex.singleMapHomologicalComplex (smallEtalePushforward f) _ 0).inv.app G ≫
    ((smallEtalePushforward f).mapHomologicalComplex _).map R.ι
  quasiIso := ⟨fun n ↦ by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · let F := smallEtalePushforward f
        let S := ShortComplex.mk (R.ι.f 0) (R.cocomplex.d 0 1) R.ι_f_zero_comp_complex_d
        have hS : S.Exact := ShortComplex.exact_of_f_is_kernel S R.isLimitKernelFork
        have hSF : (S.map F).Exact :=
          hS.map_of_mono_of_preservesKernel F (inferInstance : Mono (R.ι.f 0)) inferInstance
        have : (smallEtalePushforward f).IsRightAdjoint :=
          (smallEtalePullbackPushforwardAdjunction f).isRightAdjoint
        have hmF : Mono (S.map F).f := Functor.map_mono F (R.ι.f 0)
        refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2 ⟨hSF, hmF⟩
        exact ShortComplex.isoMk (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (F.obj G))
          (Iso.refl _) (Iso.refl _) (by erw [Category.id_comp]) (by erw [Category.id_comp])
      all_goals first
        | rfl
        | exact (show (((smallEtalePushforward f).mapHomologicalComplex _).obj
              R.cocomplex).d 0 0 = 0 from HomologicalComplex.shape _ _ _ (by simp))
    | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · rw [HomologicalComplex.exactAt_iff_isZero_homology]
        exact (hvan n).of_iso (higherDirectImageIsoHomology f R n).symm
      · exact CochainComplex.exactAt_succ_single_obj _ _⟩

/-- When `R^{n+1} f_* G = 0` for all `n`, the derived pushforward of `G[0]` is isomorphic to `(f_* G)[0]`. -/
def derivedPushSingleIso (G : SmallEtaleAbelianSheaf Y)
    (hvan : ∀ n : ℕ, IsZero ((higherDirectImage f (n + 1)).obj G)) :
    (derivedPush f).obj (single G) ≅ single ((smallEtalePushforward f).obj G) :=
  let I := injectiveResolution G
  let J := pushResolutionOfVanish f I hvan
  have : QuasiIso J.ι' := inferInstance
  DerivedCategory.Plus.ι.preimageIso
    (DerivedResolution.resolutionIso I (smallEtalePushforward f) ≪≫
      DerivedCategory.Q.mapIso (mapExtendIso (smallEtalePushforward f) I.cocomplex) ≪≫
      (asIso (DerivedCategory.Q.map J.ι')).symm ≪≫
      (plusQIso (DerivedResolution.singlePlus ((smallEtalePushforward f).obj G))).symm)

end Push

/-- The isomorphism of single complexes `A[0] ≅ B[0]` induced by an isomorphism of sheaves `A ≅ B`. -/
def singleMapIso {Y : Scheme.{0}} {A B : SmallEtaleAbelianSheaf Y} (e : A ≅ B) :
    single A ≅ single B :=
  DerivedCategory.Plus.ι.preimageIso
    (plusQIso (DerivedResolution.singlePlus A) ≪≫
      DerivedCategory.Q.mapIso ((CochainComplex.singleFunctor _ 0).mapIso e) ≪≫
      (plusQIso (DerivedResolution.singlePlus B)).symm)

/-- The derived extension by zero of a single complex `H[0]` is `(extZero H)[0]`. -/
def extPlusSingleIso {X : Scheme.{0}} (L : LocClosed X) (H : SmallEtaleAbelianSheaf L.W) :
    L.extPlus.obj (single H) ≅ single (L.extZero.obj H) :=
  DerivedCategory.Plus.ι.preimageIso
    (DerivedCategory.Plus.ι.mapIso (mapPlusQIso L.extZero (DerivedResolution.singlePlus H)) ≪≫
      plusQIso _ ≪≫
      DerivedCategory.Q.mapIso
        ((HomologicalComplex.singleMapHomologicalComplex L.extZero (ComplexShape.up ℤ) 0).app H) ≪≫
      (plusQIso (DerivedResolution.singlePlus (L.extZero.obj H))).symm)

end WeilConjectures.TraceFormula.Additivity


