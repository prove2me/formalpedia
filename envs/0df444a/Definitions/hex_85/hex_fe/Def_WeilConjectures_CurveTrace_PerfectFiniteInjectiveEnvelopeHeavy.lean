-- Prove2me | Definitions.hex_85.hex_fe.Def_WeilConjectures_CurveTrace_PerfectFiniteInjectiveEnvelopeHeavy
-- name    : WeilConjectures_CurveTrace_PerfectFiniteInjectiveEnvelopeHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:48:34.667522+00:00
-- url     : https://prove2.me/theorems/85fe3f5c-4955-5978-9649-c805b6f0a1f2
-- title:
--   An endomorphism of minimal image fixing $S$ splits onto its image
-- statement:
--   If $f$ fixes $i$ and has image of minimal cardinality among such endomorphisms, its image is a retract of $E$ (`minimal_image_retract`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Theorems.hex_f9.hex_91.Thm_WeilConjectures_CurveTrace_FiniteEnvelope_minimal_image_injective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # An endomorphism of minimal image fixing $S$ splits onto its image -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace.FiniteEnvelope

variable {R : Type} [Ring R] {S E : Type*} [AddCommGroup S] [Module R S]
  [AddCommGroup E] [Module R E] [Finite E] (i : S →ₗ[R] E)

theorem minimal_image_retract (f : E →ₗ[R] E)
    (hf : MinimalFor (fixes i) (fun t => Nat.card t.range) f) :
    ∃ r : E →ₗ[R] f.range, r.comp f.range.subtype = LinearMap.id := by
  let u : f.range →ₗ[R] f.range := f.rangeRestrict.comp f.range.subtype
  have hu : Function.Injective u := by
    intro x y h
    exact minimal_image_injective i f hf f hf.prop (congrArg Subtype.val h)
  let e := LinearEquiv.ofBijective u ⟨hu, (Finite.injective_iff_surjective).1 hu⟩
  refine ⟨e.symm.toLinearMap.comp f.rangeRestrict, ?_⟩
  apply LinearMap.ext
  intro x
  exact e.symm_apply_apply x

end WeilConjectures.CurveTrace.FiniteEnvelope


