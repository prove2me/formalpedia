-- Prove2me | Definitions.hex_5c.hex_e1.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonActions
-- name    : WeilConjectures_CurveTrace_PerfectComponentsComparisonActions
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:39:55.018566+00:00
-- url     : https://prove2.me/theorems/5ce19be2-9a6d-5a6e-97ae-db74682a66a8
-- title:
--   Frobenius and deck transformations on the geometric frame cover
-- statement:
--   For $c:X\to\operatorname{Spec}k$, $k$ finite, an open $U$ and a finite frame cover $R$ of $L$ on $U$:
--   - `pullbackRightAut`, `pullbackLeftAut`: automorphisms of a fibre product from automorphisms of a factor.
--   - `frameOpen`, `frameTotal`, `frameProjection`: $U_{\bar k}$, $P_{\bar k}$ and the finite projection between them.
--   - `frameOpenFrobenius`, `frameCoverFrobenius`: the Frobenius automorphisms of $U_{\bar k}$ and $P_{\bar k}$; `frameCoverDeck a`: the deck transformation of $a$ on $P_{\bar k}$; both commute with the projection.
--   - `frameTotalGeometricIso`: $P_{\bar k}$ as the base change of $P\to\operatorname{Spec}k$.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5e.hex_b8.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonSemilinear
import Definitions.hex_16.hex_82.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonSource
import Definitions.hex_c2.hex_74.Def_WeilConjectures_CurveTrace_PerfectComponentsFrame

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Frobenius and deck transformations on the geometric frame cover -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ParallelComponents.Comparison

/-- An automorphism of a fibre product from an automorphism of the right factor. -/
def pullbackRightAut {Y U B : Scheme.{0}} (q : Y ⟶ U) (s : B ⟶ U)
    (a : Aut B) (ha : a.hom ≫ s = s) : Aut (pullback q s) :=
  asIso (pullback.map q s q s (𝟙 Y) a.hom (𝟙 U) (by simp)
    (by simpa only [Category.comp_id] using ha.symm))

/-- An automorphism of a fibre product from an automorphism of the left factor. -/
def pullbackLeftAut {Y U B : Scheme.{0}} (q : Y ⟶ U) (s : B ⟶ U)
    (a : Aut Y) (ha : a.hom ≫ q = q) : Aut (pullback q s) :=
  asIso (pullback.map q s q s a.hom (𝟙 B) (𝟙 U)
    (by simpa only [Category.comp_id] using ha.symm) (by simp))

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k)) (U : X.Opens)
  {L : SmallEtaleAbelianSheaf U.toScheme} {M : Type} [AddCommGroup M] [Finite M]
  (R : FiniteFrameCover L M)

/-- The base change of the open to the algebraic closure. -/
abbrev frameOpen := openBase U.ι (pullback.fst c (toBase k))
/-- The base change of the frame cover to the algebraic closure. -/
abbrev frameTotal := coverBase U.ι R.P.hom (pullback.fst c (toBase k))
/-- The finite projection of the geometric frame cover. -/
abbrev frameProjection : frameTotal c U R ⟶ frameOpen c U :=
  finiteProjection U.ι R.P.hom (pullback.fst c (toBase k))

local instance actualFrameProjectionFinite : IsFinite (frameProjection c U R) := by
  have : IsFinite R.P.hom := R.finite_projection
  infer_instance

/-- The Frobenius automorphism of the geometric open. -/
def frameOpenFrobenius : Aut (frameOpen c U) :=
  asIso (pullback.map U.ι (pullback.fst c (toBase k)) U.ι (pullback.fst c (toBase k))
    (𝟙 U.toScheme) (inv (tauSigma p c)) (𝟙 X) (by simp)
    (by simpa only [Category.comp_id] using (inverseTau_comp_projection p c).symm))

theorem frameOpenFrobenius_projection :
    (frameOpenFrobenius p c U).hom ≫ openProjection U.ι (pullback.fst c (toBase k)) =
      openProjection U.ι (pullback.fst c (toBase k)) := by
  simp [frameOpenFrobenius, openProjection, pullback.map]

theorem frameOpenFrobenius_inclusion :
    (frameOpenFrobenius p c U).hom ≫ openInclusion U.ι (pullback.fst c (toBase k)) =
      openInclusion U.ι (pullback.fst c (toBase k)) ≫ inv (tauSigma p c) := by
  simp [frameOpenFrobenius, openInclusion, pullback.map]

/-- The Frobenius automorphism of the geometric frame cover. -/
def frameCoverFrobenius : Aut (frameTotal c U R) :=
  pullbackRightAut R.P.hom (openProjection U.ι (pullback.fst c (toBase k)))
    (frameOpenFrobenius p c U) (frameOpenFrobenius_projection p c U)

theorem frameCoverFrobenius_square :
    (frameCoverFrobenius p c U R).hom ≫ frameProjection c U R =
      frameProjection c U R ≫ (frameOpenFrobenius p c U).hom := by
  simp [frameCoverFrobenius, pullbackRightAut, frameProjection, finiteProjection, pullback.map]

/-- A deck transformation of the geometric frame cover. -/
def frameCoverDeck (a : AddAut M) : Aut (frameTotal c U R) :=
  pullbackLeftAut R.P.hom (openProjection U.ι (pullback.fst c (toBase k)))
    (FrameCover.deckSchemeIso R.toRelRepr a) (MorphismProperty.Over.w (FrameCover.deck R.toRelRepr a))

theorem frameCoverDeck_square (a : AddAut M) :
    (frameCoverDeck c U R a).hom ≫ frameProjection c U R = frameProjection c U R := by
  simp [frameCoverDeck, pullbackLeftAut, frameProjection, finiteProjection, pullback.map]

/-- The geometric frame cover as a base change of the frame cover. -/
def frameTotalGeometricIso : frameTotal c U R ≅ geom (R.P.hom ≫ U.ι ≫ c) :=
  pullbackRightPullbackFstIso U.ι (pullback.fst c (toBase k)) R.P.hom ≪≫
    pullbackRightPullbackFstIso c (toBase k) (R.P.hom ≫ U.ι) ≪≫
      pullback.congrHom (Category.assoc R.P.hom U.ι c) rfl

end WeilConjectures.CurveTrace.ParallelComponents.Comparison


