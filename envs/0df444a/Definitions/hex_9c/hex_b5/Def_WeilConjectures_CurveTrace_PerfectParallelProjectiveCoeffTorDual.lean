-- Prove2me | Definitions.hex_9c.hex_b5.Def_WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorDual
-- name    : WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorDual
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:04.175914+00:00
-- url     : https://prove2.me/theorems/9cb5cd50-d158-5190-9003-6e4a635190a2
-- title:
--   Bounded-above complexes have bounded-above projective resolutions
-- statement:
--   Let $\mathcal C$ be an abelian category with enough projectives and $K$ a cochain complex indexed by $\mathbb Z$, strictly concentrated in degrees $\le b$. There are a complex $P$ of projective objects, strictly concentrated in degrees $\le b$, and a quasi-isomorphism $P\to K$. In particular this holds for complexes of modules over a commutative ring.
--
--   The proof dualizes Mathlib's bounded-below injective resolutions through the opposite category (`unDual`, `unDualMap`; the latter preserves quasi-isomorphisms).
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Factorizations.CM5a

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Bounded-above complexes have bounded-above projective resolutions -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
namespace WeilConjectures.CurveTrace.ProjectiveCoeff.Tor
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type*} [Category* C] [Abelian C]

/-- A complex in `𝒞ᵒᵖ` as a complex in `𝒞`, indices reversed. -/
abbrev unDual (L : CochainComplex Cᵒᵖ ℤ) : CochainComplex C ℤ :=
  ((CochainComplex.opEquivalence C).inverse.obj L).unop

/-- The map induced by `unDual` on morphisms (contravariant). -/
abbrev unDualMap {L M : CochainComplex Cᵒᵖ ℤ} (f : L ⟶ M) : unDual M ⟶ unDual L :=
  ((CochainComplex.opEquivalence C).inverse.map f).unop

lemma unDualMap_quasiIso {L M : CochainComplex Cᵒᵖ ℤ} (f : L ⟶ M) [QuasiIso f] :
    QuasiIso (unDualMap f) := by
  rw [quasiIso_iff]
  intro q
  rw [quasiIsoAt_iff' _ (q - 1) q (q + 1) (by simp) (by simp)]
  let φ := (shortComplexFunctor' Cᵒᵖ (.up ℤ) (-(q + 1)) (-q) (-(q - 1))).map f
  haveI : ShortComplex.QuasiIso φ :=
    (quasiIsoAt_iff' f (-(q + 1)) (-q) (-(q - 1))
      (by simp; lia) (by simp; lia)).1 inferInstance
  exact ShortComplex.quasiIso_unopMap φ

theorem exists_boundedProjectiveResolution [EnoughProjectives C]
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsStrictlyLE b] :
    ∃ (P : CochainComplex C ℤ) (π : P ⟶ K),
      QuasiIso π ∧ P.IsStrictlyLE b ∧ (∀ q : ℤ, Projective (P.X q)) := by
  let K' := (CochainComplex.opEquivalence C).functor.obj (op K)
  haveI : K'.IsStrictlyGE (-b) := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro q hq
    exact (K.isZero_of_isStrictlyLE b (-q) (by lia)).op
  obtain ⟨L, i, hi, hL, hb⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K' (-b)
  letI := hi
  letI := hb
  letI : ∀ q : ℤ, Injective (L.X q) := hL
  let P := unDual L
  let e : unDual K' ≅ K := ((CochainComplex.opEquivalence C).unitIso.app (op K)).unop
  haveI : QuasiIso (unDualMap i) := unDualMap_quasiIso i
  refine ⟨P, unDualMap i ≫ e.hom, inferInstance, ?_, ?_⟩
  · rw [CochainComplex.isStrictlyLE_iff]
    intro q hq
    exact (L.isZero_of_isStrictlyGE (-b) (-q) (by lia)).unop
  · intro q
    change Projective (unop (L.X (-q)))
    infer_instance

theorem exists_module_boundedProjectiveResolution {R : Type} [CommRing R]
    (K : CochainComplex (ModuleCat.{1} R) ℤ) (b : ℤ) [K.IsStrictlyLE b] :
    ∃ (P : CochainComplex (ModuleCat.{1} R) ℤ) (π : P ⟶ K),
      QuasiIso π ∧ P.IsStrictlyLE b ∧ (∀ q : ℤ, Projective (P.X q)) :=
  exists_boundedProjectiveResolution K b

end WeilConjectures.CurveTrace.ProjectiveCoeff.Tor


