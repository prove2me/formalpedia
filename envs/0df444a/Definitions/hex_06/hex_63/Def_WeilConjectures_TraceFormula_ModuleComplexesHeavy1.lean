-- Prove2me | Definitions.hex_06.hex_63.Def_WeilConjectures_TraceFormula_ModuleComplexesHeavy1
-- name    : WeilConjectures_TraceFormula_ModuleComplexesHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:14:15.448279+00:00
-- url     : https://prove2.me/theorems/06635362-0b83-587d-9914-02c609676ae7
-- title:
--   Two-out-of-three for quasi-isomorphisms of concrete complexes
-- statement:
--   If $g\circ f$ and $g$ are quasi-isomorphisms of concrete complexes of $R$-modules, so is $f$ (`IsQIso.of_comp_left`).
--
--   **Formalization Note.** Companion file of `WeilConjectures_TraceFormula_ModuleComplexes`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   Auxiliary material of this formalization (ℓ-adic trace formula), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Theorems.hex_ce.hex_a0.Thm_WeilConjectures_TraceFormula_Model_Cx_isQIso_of_bijective
import Mathlib
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Two-out-of-three for quasi-isomorphisms of concrete complexes -/

noncomputable section

namespace WeilConjectures.TraceFormula.Model

universe u u' u'' v v' v''

attribute [instance] Cx.acg Cx.mod

namespace Cx

section Chain

variable {R : Type u} [CommRing R] {S : Type u'} [CommRing S] {T : Type u''} [CommRing T]
  {σ : R →+* S} {τ : S →+* T} {κ : R →+* T} [RingHomCompTriple σ τ κ]
  {C : Cx.{u, v} R} {D : Cx.{u', v'} S} {E : Cx.{u'', v''} T}

variable {f g : ∀ i, C.X i →ₛₗ[σ] D.X i}

end Chain

section QIso

variable {R : Type u} [CommRing R] {C : Cx.{u, v} R} {D : Cx.{u, v'} R} {E : Cx.{u, v''} R}

variable {f : ∀ i, C.X i →ₗ[R] D.X i}

lemma IsQIso.of_comp_left {k : ∀ i, D.X i →ₗ[R] E.X i} (hf : IsChain C D f) (hk : IsChain D E k)
    (hq : IsQIso C E fun i ↦ (k i).comp (f i)) (hq' : IsQIso D E k) : IsQIso C D f :=
  isQIso_of_bijective hf fun i ↦ by
    have h1 : (Hmap (hf.comp hk) i : C.H i → E.H i) = Hmap hk i ∘ Hmap hf i :=
      funext (Hmap_comp_apply hf hk i)
    have h2 := hq.bijective_Hmap (hf.comp hk) i
    rw [h1] at h2
    exact (Function.Bijective.of_comp_iff' (hq'.bijective_Hmap hk i) _).mp h2

variable {L : Cx.{u, v''} R} {w : ∀ i, D.X i →ₗ[R] L.X i}

end QIso

end Cx

end WeilConjectures.TraceFormula.Model


