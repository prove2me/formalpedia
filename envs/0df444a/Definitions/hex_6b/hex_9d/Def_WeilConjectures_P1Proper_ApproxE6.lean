-- Prove2me | Definitions.hex_6b.hex_9d.Def_WeilConjectures_P1Proper_ApproxE6
-- name    : WeilConjectures_P1Proper_ApproxE6
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:29:14.760189+00:00
-- url     : https://prove2.me/theorems/6b9dba2d-b1ed-5bb9-a13d-5a7870a47b3d
-- title:
--   The completed base change and the complete case of extending finite étale covers
-- statement:
--   For a local ring $A$ with $\mathfrak m$-adic completion $\hat A$, the file introduces `evκ`: $\hat A\to\kappa$ (it restricts to the residue map on $A$), `ιhat`: $\operatorname{Spec}\hat A\to\operatorname{Spec}A$, `fibreToHat f`: the map from the closed fibre $X_0$ to $X\times_A\hat A$, and the proposition `CompleteCaseHyp A`: for every proper $X$ over $A$, every finite étale $U_0\to X_0$ is the pullback along `fibreToHat` of a finite étale cover of $X\times_A\hat A$.
-- source:
--   Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Lemma 9.1 (tag 0A48), proof, complete Noetherian case, p. 19. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d0.hex_9f.Def_WeilConjectures_ArtinApprox_Induction
import Definitions.hex_f0.hex_d6.Def_WeilConjectures_ArtinApprox_PolyCoeffs
import Definitions.hex_05.hex_5e.Def_WeilConjectures_ArtinApprox_ReductionMain
import Definitions.hex_f9.hex_aa.Def_WeilConjectures_P1Proper_ClosedFibreFiniteCovers
import Definitions.hex_d4.hex_20.Def_WeilConjectures_P1Proper_LimitDescent

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The completed base change and the complete case of extending finite étale covers -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace WeilConjectures.P1Proper.ApproxE6

open WeilConjectures.P1Proper WeilConjectures.P1Proper.FFaith WeilConjectures.P1Proper.LimitDescent WeilConjectures.ArtinApprox

set_option backward.isDefEq.respectTransparency.types false

universe u

variable (A : Type u) [CommRing A] [IsLocalRing A]

/-- The map from the completion of `A` to its residue field. -/
abbrev evκ : AdicCompletion (maximalIdeal A) A →+* ResidueField A :=
  (AdicCompletion.evalOneₐ (maximalIdeal A)).toRingHom

/-- The morphism `Spec Â → Spec A`. -/
abbrev ιhat : Spec (CommRingCat.of (AdicCompletion (maximalIdeal A) A)) ⟶
    Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (AdicCompletion (maximalIdeal A) A)))

lemma evκ_comp_algebraMap :
    (evκ A).comp (algebraMap A (AdicCompletion (maximalIdeal A) A)) = residue A :=
  AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk _

variable {A}

/-- The closed fibre of `X` mapped into `X ×_A Â`. -/
def fibreToHat {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A)) :
    fibre f ⟶ pullback f (ιhat A) :=
  pullback.lift (pullback.fst f (ικ A)) (pullback.snd f (ικ A) ≫ Spec.map (CommRingCat.ofHom (evκ A)))
    (by rw [pullback.condition, Category.assoc, specMap_comp_specMap, evκ_comp_algebraMap])

variable (A)

/-- Finite étale covers of the closed fibre extend to `X ×_A Â`. -/
def CompleteCaseHyp : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of A)), IsProper f →
    ∀ (U₀ : Scheme.{u}) (q₀ : U₀ ⟶ fibre f), IsFinite q₀ → AlgebraicGeometry.Etale q₀ →
      ∃ (U' : Scheme.{u}) (G : U' ⟶ pullback f (ιhat A)) (j : U₀ ⟶ U'),
        IsFinite G ∧ AlgebraicGeometry.Etale G ∧ IsPullback j q₀ G (fibreToHat f)

variable {A}

end WeilConjectures.P1Proper.ApproxE6


