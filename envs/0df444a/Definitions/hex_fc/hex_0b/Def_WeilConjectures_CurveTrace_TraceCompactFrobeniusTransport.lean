-- Prove2me | Definitions.hex_fc.hex_0b.Def_WeilConjectures_CurveTrace_TraceCompactFrobeniusTransport
-- name    : WeilConjectures_CurveTrace_TraceCompactFrobeniusTransport
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:05:53.693257+00:00
-- url     : https://prove2.me/theorems/fc0b811f-6cd1-55d7-ae71-2be1e867a15b
-- title:
--   Frobenius on compactly supported cohomology from a coefficient action
-- statement:
--   `shriekCoefficientIso`: for a cartesian square of automorphisms $q$ of $U$ and $f$ of $X$ over an open $j$, an isomorphism $q^{*}K\cong K$ induces $f^{*}j_!K\cong j_!K$; `compactShriekFrobeniusIso`: the Frobenius case; `compactGeometricOpenMap`: the open immersion of geometric pieces for $U'\subseteq U$, with its cartesian square.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.5 (tag 03S6): extension by zero commutes with base change, p. 115. Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Definition 3.4 (tag 03SQ): the geometric Frobenius $\pi_X$ and its base change to $X_{\bar k}$, p. 3. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f0.hex_7d.Def_WeilConjectures_CurveTrace_TraceGodementTotalBase

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Frobenius on compactly supported cohomology from a coefficient action -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

section Action

variable {X U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (f : End X) [IsIso f]
  (q : End U) [IsIso q] (H : IsPullback q j j f)

/-- An action on a complex transported through extension by zero. -/
def shriekCoefficientIso (K : DerivedCategory.Plus (Sheaves U n))
    (a : (exactDerivedPlusFunctor (coefficientPullback n q)).obj K ≅ K) :
    (exactDerivedPlusFunctor (coefficientPullback n f)).obj ((nativeDerivedShriekPlus j n).obj K) ≅
      (nativeDerivedShriekPlus j n).obj K :=
  (nativeShriekPullbackPlusIso n j f q j H).app K ≪≫ (nativeDerivedShriekPlus j n).mapIso a

variable {U₂ : Scheme.{0}} (j₂ : U₂ ⟶ X) [IsOpenImmersion j₂] (q₂ : End U₂) [IsIso q₂]
  (H₂ : IsPullback q₂ j₂ j₂ f)

end Action

section Compact

variable {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]

/-- The Frobenius isomorphism on the extended complex. -/
abbrev compactShriekFrobeniusIso (L : DerivedCategory.Plus (Sheaves U n)) :=
  shriekCoefficientIso n (compactGeometricInclusion c j) (inv (tauSigma p c))
    (compactGeometricFrobenius p c j).hom (compactGeometricFrobenius_cartesian p c j)
    ((pullbackPlus n (compactGeometricProjection c j)).obj L)
    ((compactCoefficientFrobeniusPlusIso n p c j).app L)

section OpenMap

variable {U' : Scheme.{0}} (j' : U' ⟶ U) [IsOpenImmersion j']

/-- The inclusion of geometric open pieces for nested opens. -/
def compactGeometricOpenMap : compactGeometricOpen c (j' ≫ j) ⟶ compactGeometricOpen c j :=
  pullback.lift (pullback.fst (j' ≫ j) (pullback.fst c (toBase κ)) ≫ j')
    (pullback.snd (j' ≫ j) (pullback.fst c (toBase κ))) (by
      rw [Category.assoc, pullback.condition])

@[reassoc (attr := simp)]
theorem compactGeometricOpenMap_inclusion :
    compactGeometricOpenMap c j j' ≫ compactGeometricInclusion c j =
      compactGeometricInclusion c (j' ≫ j) :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem compactGeometricOpenMap_projection :
    compactGeometricOpenMap c j j' ≫ compactGeometricProjection c j =
      compactGeometricProjection c (j' ≫ j) ≫ j' :=
  pullback.lift_fst _ _ _

theorem compactGeometricOpenMap_isPullback :
    IsPullback (compactGeometricOpenMap c j j') (compactGeometricProjection c (j' ≫ j))
      (compactGeometricProjection c j) j' := by
  refine IsPullback.of_right (h₁₂ := compactGeometricInclusion c j) (h₂₂ := j)
    (v₁₃ := pullback.fst c (toBase κ)) ?_ (compactGeometricOpenMap_projection c j j')
    (IsPullback.of_hasPullback j (pullback.fst c (toBase κ))).flip
  rw [compactGeometricOpenMap_inclusion]
  exact (IsPullback.of_hasPullback (j' ≫ j) (pullback.fst c (toBase κ))).flip

/-- That inclusion is an open immersion. Registered as an instance. -/
instance compactGeometricOpenMap_isOpenImmersion :
    IsOpenImmersion (compactGeometricOpenMap c j j') := by
  rw [← (compactGeometricOpenMap_isPullback c j j').isoPullback_hom_fst]
  infer_instance

end OpenMap

variable {U₂ : Scheme.{0}} (j₂ : U₂ ⟶ X) [IsOpenImmersion j₂]

end Compact

end WeilConjectures.CurveTrace.Trace


