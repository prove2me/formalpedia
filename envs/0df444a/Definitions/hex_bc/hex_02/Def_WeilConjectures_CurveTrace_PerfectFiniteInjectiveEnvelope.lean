-- Prove2me | Definitions.hex_bc.hex_02.Def_WeilConjectures_CurveTrace_PerfectFiniteInjectiveEnvelope
-- name    : WeilConjectures_CurveTrace_PerfectFiniteInjectiveEnvelope
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:23.142932+00:00
-- url     : https://prove2.me/theorems/bc021715-9164-51f3-8870-6b0cd1d77ec6
-- title:
--   Endomorphisms fixing a submodule; retracts of injectives
-- statement:
--   For $i:S\to E$ with $E$ finite, `fixes i f`: $f\circ i=i$. A retract of an injective module is injective.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Order.Minimal
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_66.hex_aa.Def_WeilConjectures_CurveTrace_PerfectFiniteGroupModules

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Endomorphisms fixing a submodule; retracts of injectives -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace.FiniteEnvelope

variable {R : Type} [Ring R] {S E : Type*} [AddCommGroup S] [Module R S]
  [AddCommGroup E] [Module R E] [Finite E] (i : S →ₗ[R] E)

/-- An endomorphism of `E` restricts to the identity along `i`. -/
def fixes (f : E →ₗ[R] E) : Prop := f.comp i = i

theorem injective_of_retract [Module.Injective R E] (T : Submodule R E)
    (r : E →ₗ[R] T) (hr : r.comp T.subtype = LinearMap.id) : Module.Injective R T := by
  constructor
  intro X Y _ _ _ _ j hj h
  obtain ⟨l, hl⟩ := Module.Injective.extension_property R E X Y j hj (T.subtype.comp h)
  refine ⟨r.comp l, fun x => ?_⟩
  change r (l (j x)) = h x
  rw [show l (j x) = (h x).val from DFunLike.congr_fun hl x]
  exact DFunLike.congr_fun hr (h x)

end WeilConjectures.CurveTrace.FiniteEnvelope


