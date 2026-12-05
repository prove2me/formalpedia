-- Prove2me | Definitions.hex_50.hex_54.Def_WeilConjectures_TraceFormula_ProjStalk
-- name    : WeilConjectures_TraceFormula_ProjStalk
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:41:21.135639+00:00
-- url     : https://prove2.me/theorems/5054021a-6f01-51d4-aa2b-18001abfd79d
-- title:
--   The closed fibre of a projective scheme over a strict henselization
-- statement:
--   For $f:Y\to S$ a closed subscheme of $\mathbb P^N_S$ and a geometric point $s$: `Yκ f s` is the fibre of the base change of $Y$ to $\mathcal O^{sh}_s$ over its closed point, with `gκ` its inclusion; both squares are pullbacks.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_57.hex_d0.Def_WeilConjectures_TraceFormula_ProjDegShift
import Definitions.hex_80.hex_b5.Def_WeilConjectures_TraceFormula_ProjMuSourceFibre

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The closed fibre of a projective scheme over a strict henselization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

lemma isPullback_congr {C : Type*} [Category* C] {P X Y Z : C} {fst : P ⟶ X} {snd snd' : P ⟶ Y}
    {f f' : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) (h₁ : snd = snd') (h₂ : f = f') :
    IsPullback fst snd' f' g := by
  subst h₁ h₂
  exact h

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {Y : Scheme.{0}} (f : Y ⟶ Spec (.of A)) (N : ℕ)
  (j : Y ⟶ PS A N) [IsClosedImmersion j] (hj : j ≫ ProjSpace.π A N = f)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))

/-- The closed fibre of the base change of `Y` to the strict henselization at `s`. -/
abbrev Yκ : Scheme.{0} := pullback (pullback.snd f (tc s)) (iO s)

/-- The inclusion of the closed fibre `Yκ f s`. -/
abbrev gκ : Yκ f s ⟶ pullback f (tc s) := pullback.fst (pullback.snd f (tc s)) (iO s)

omit [IsClosedImmersion j] in
include hj in

lemma isPullback_Ysh_PS :
    IsPullback (pullback.fst f (tc s))
      ((isPullback_PS_tc s N).lift (pullback.fst f (tc s) ≫ j) (pullback.snd f (tc s))
        (by rw [Category.assoc, hj, pullback.condition])) j (ProjSpace.map A (OSh s) N) := by
  exact IsPullback.of_bot' (isPullback_congr (IsPullback.of_hasPullback f (tc s)) rfl hj.symm)
    (isPullback_PS_tc s N)

omit [IsClosedImmersion j] in
include hj in

lemma isPullback_Yκ :
    IsPullback (gκ f s)
      ((ProjSpace.isPullback_map (OSh s) (κO s) N).lift
        (gκ f s ≫ (isPullback_PS_tc s N).lift (pullback.fst f (tc s) ≫ j) (pullback.snd f (tc s))
          (by rw [Category.assoc, hj, pullback.condition]))
        (pullback.snd (pullback.snd f (tc s)) (iO s))
        (by rw [Category.assoc, IsPullback.lift_snd, pullback.condition]; rfl))
      ((isPullback_PS_tc s N).lift (pullback.fst f (tc s) ≫ j) (pullback.snd f (tc s))
        (by rw [Category.assoc, hj, pullback.condition]))
      (ProjSpace.map (OSh s) (κO s) N) := by
  exact IsPullback.of_bot' (isPullback_congr (IsPullback.of_hasPullback (pullback.snd f (tc s)) (iO s))
    rfl ((isPullback_PS_tc s N).lift_snd (pullback.fst f (tc s) ≫ j) (pullback.snd f (tc s))
      (by rw [Category.assoc, hj, pullback.condition])).symm)
    (ProjSpace.isPullback_map (OSh s) (κO s) N)

end WeilConjectures.TraceFormula.Proj


