-- Prove2me | Definitions.hex_b6.hex_f7.Def_WeilConjectures_TraceFormula_ModuleComplexesHeavy2
-- name    : WeilConjectures_TraceFormula_ModuleComplexesHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:14:26.949773+00:00
-- url     : https://prove2.me/theorems/b6f7c19f-8f14-5a61-af8d-c6f446589305
-- title:
--   Homotopic maps of complexes are quasi-isomorphisms together
-- statement:
--   A chain map homotopic to a quasi-isomorphism is a quasi-isomorphism (`IsQIso.of_htp`).
--
--   **Formalization Note.** Companion file of `WeilConjectures_TraceFormula_ModuleComplexes`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   Auxiliary material of this formalization (ℓ-adic trace formula), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Theorems.hex_98.hex_3b.Thm_WeilConjectures_TraceFormula_Model_Cx_Hmap_eq_of_htp
import Theorems.hex_ce.hex_a0.Thm_WeilConjectures_TraceFormula_Model_Cx_isQIso_of_bijective
import Mathlib
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Homotopic maps of complexes are quasi-isomorphisms together -/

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

lemma IsQIso.of_htp {g : ∀ i, C.X i →ₗ[R] D.X i} (hf : IsChain C D f) (hg : IsChain C D g)
    (hq : IsQIso C D f) (h : Htp C D f g) : IsQIso C D g :=
  isQIso_of_bijective hg fun i ↦ by
    have : (Hmap hg i : C.H i → D.H i) = Hmap hf i := funext (Hmap_eq_of_htp hf hg h i)
    rw [this]
    exact hq.bijective_Hmap hf i

variable {L : Cx.{u, v''} R} {w : ∀ i, D.X i →ₗ[R] L.X i}

end QIso

end Cx

end WeilConjectures.TraceFormula.Model


