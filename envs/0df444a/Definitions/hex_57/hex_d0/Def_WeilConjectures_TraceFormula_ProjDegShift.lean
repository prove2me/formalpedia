-- Prove2me | Definitions.hex_57.hex_d0.Def_WeilConjectures_TraceFormula_ProjDegShift
-- name    : WeilConjectures_TraceFormula_ProjDegShift
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:23:54.938472+00:00
-- url     : https://prove2.me/theorems/57d0860e-0b63-5312-a520-108878f78183
-- title:
--   Cokernels of monomorphisms
-- statement:
--   For a monomorphism $m:F\to G$: `sesOf m` is the short exact sequence $0\to F\to G\to\operatorname{coker}m\to0$, and a degree-0 Ext class killed by $m$ is zero.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_23.Def_WeilConjectures_TraceFormula_ProjGoodFinite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cokernels of monomorphisms -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

namespace WeilConjectures.Gabber

universe w w' u u' v v'

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasExt.{w} 𝒜]
  {ℬ : Type u'} [Category.{v'} ℬ] [Abelian ℬ] [HasExt.{w'} ℬ]
  (R : 𝒜 ⥤ ℬ) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  {O : 𝒜} {O' : ℬ} (τ : O' ⟶ R.obj O)

lemma eq_zero_of_comp_mono_zero {X F G : 𝒜} (m : F ⟶ G) [Mono m] (x : Ext X F 0)
    (hx : x.comp (Ext.mk₀ m) (add_zero 0) = 0) : x = 0 := by
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective X F).2 x
  rw [Ext.mk₀_comp_mk₀, Ext.mk₀_eq_zero_iff] at hx
  rw [(cancel_mono m).1 (hx.trans zero_comp.symm), Ext.mk₀_zero]

variable (T : 𝒜 → Prop)

/-- The short complex `F ⟶ G ⟶ coker m`. -/
abbrev sesOf {F G : 𝒜} (m : F ⟶ G) : ShortComplex 𝒜 :=
  ShortComplex.mk m (cokernel.π m) (cokernel.condition m)

omit [HasExt.{w} 𝒜] in
lemma sesOf_shortExact {F G : 𝒜} (m : F ⟶ G) [Mono m] : (sesOf m).ShortExact :=
  { exact := ShortComplex.exact_cokernel m }

end WeilConjectures.Gabber


