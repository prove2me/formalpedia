-- Prove2me | Definitions.hex_8e.hex_ff.Def_WeilConjectures_PoincareDuality_TraceFKRefinementWeight
-- name    : WeilConjectures_PoincareDuality_TraceFKRefinementWeight
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:37:38.845873+00:00
-- url     : https://prove2.me/theorems/8eff3e25-f8f5-5ba7-ba7a-d2b29aebd5ed
-- title:
--   Fibre points along a model
-- statement:
--   The maps of fibres and of fibre points between $a$ and $p$ for $a=j\circ p$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4e.hex_7d.Def_WeilConjectures_Etale_ShriekFiniteEtale
import Definitions.hex_ac.hex_cf.Def_WeilConjectures_Etale_TraceFlatCompositionSum
import Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Fibre points along a model -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale

open WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

section OpenFibre

variable {K : Type} [Field K] {U P Y : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) {a : U ⟶ Y} (ha : a = j ≫ p)
    (s : Spec (.of K) ⟶ Y)

/-- The map of fibres from `a` to `p`. -/
private def refinementOpenFibreMap : pullback s a ⟶ pullback s p :=
  pullback.lift (pullback.fst s a) (pullback.snd s a ≫ j)
    (by rw [Category.assoc, ← ha, pullback.condition])

variable [IsOpenImmersion j] [IsFinite p]

end OpenFibre

section Weight

variable {K : Type} [Field K] [IsAlgClosed K]
    {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y) {a : U ⟶ Y}
    (ha : a = j ≫ p) [IsOpenImmersion j] [IsFinite p]
    (s : Spec (.of K) ⟶ Y) (t : FibPt a s)

/-- A point of the fibre of `a`, as a point of its own fibre. -/
private def refinementOpenFibrePoint : FibPt (pullback.fst s a) (𝟙 _) :=
  ⟨geometricLift a s t, pullback.lift_fst _ _ _⟩

/-- A point of the fibre of `a`, as a point of the fibre of `p`. -/
def refinementModelPoint : FibPt p s :=
  ⟨t.val ≫ j, (Category.assoc _ _ _).trans ((congrArg (t.val ≫ ·) ha.symm).trans t.property)⟩

end Weight

end WeilConjectures.PoincareDuality.TraceFK


