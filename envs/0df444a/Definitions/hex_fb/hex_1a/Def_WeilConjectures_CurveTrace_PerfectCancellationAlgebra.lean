-- Prove2me | Definitions.hex_fb.hex_1a.Def_WeilConjectures_CurveTrace_PerfectCancellationAlgebra
-- name    : WeilConjectures_CurveTrace_PerfectCancellationAlgebra
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:08:58.957179+00:00
-- url     : https://prove2.me/theorems/fb1a8adc-33c2-5c5f-8119-54168a219285
-- title:
--   Complements of a retract of an injective module
-- statement:
--   For an $R$-module $I$, a submodule $T$ and a retraction $r:I\to T$: `complementProjection`: $I\to\ker r$, $x\mapsto x-r(x)$, a retraction; $\ker r$ is injective if $I$ is, and for $d:I\to N$ with $\ker d\subseteq T$, $d$ is injective on $\ker r$.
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
import Definitions.hex_bc.hex_02.Def_WeilConjectures_CurveTrace_PerfectFiniteInjectiveEnvelope

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Complements of a retract of an injective module -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace.CancellationAlgebra

variable {R : Type} [Ring R] (I : ModuleCat.{1} R) (T : Submodule R I)
  (r : I →ₗ[R] T) (hr : r.comp T.subtype = LinearMap.id)

/-- The projection onto the kernel of a retraction. -/
def complementProjection : I →ₗ[R] LinearMap.ker r :=
  (LinearMap.id - T.subtype.comp r).codRestrict _ (fun x => by
    change r (x - (r x).val) = 0
    rw [map_sub, show r (r x).val = r x from DFunLike.congr_fun hr (r x), sub_self])

theorem complementProjection_retract :
    (complementProjection I T r hr).comp (LinearMap.ker r).subtype = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change x.val - (r x.val).val = x.val
  rw [x.property]
  simp

include hr in
theorem complement_injective [Module.Injective R I] : Module.Injective R (LinearMap.ker r) := by
  constructor
  intro X Y _ _ _ _ j hj f
  obtain ⟨g, hg⟩ := Module.Injective.extension_property R I X Y j hj
    ((LinearMap.ker r).subtype.comp f)
  refine ⟨(complementProjection I T r hr).comp g, fun x => ?_⟩
  change complementProjection I T r hr (g (j x)) = f x
  rw [show g (j x) = (f x).val from DFunLike.congr_fun hg x]
  exact DFunLike.congr_fun (complementProjection_retract I T r hr) (f x)

variable (N : ModuleCat.{1} R) (d : I →ₗ[R] N) (hk : LinearMap.ker d ≤ T)

include hr hk in
theorem complement_d_injective : Function.Injective (d.comp (LinearMap.ker r).subtype) := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  have hxT : x.val ∈ T := hk hx
  have hy : r x.val = (⟨x.val, hxT⟩ : T) := DFunLike.congr_fun hr ⟨x.val, hxT⟩
  have hz : (⟨x.val, hxT⟩ : T) = 0 := hy.symm.trans x.property
  apply Subtype.ext
  exact congrArg (fun y : T => (y : I)) hz

end WeilConjectures.CurveTrace.CancellationAlgebra


