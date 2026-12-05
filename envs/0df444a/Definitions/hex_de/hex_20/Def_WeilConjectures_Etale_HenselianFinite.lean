-- Prove2me | Definitions.hex_de.hex_20.Def_WeilConjectures_Etale_HenselianFinite
-- name    : WeilConjectures_Etale_HenselianFinite
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:13.869815+00:00
-- url     : https://prove2.me/theorems/de202e84-9723-5ab3-8dca-4690d024405f
-- title:
--   Local factors of a ring by idempotents
-- statement:
--   Auxiliary lemmas: the Jacobson radical of a nonzero ring is proper (`jacobson_bot_ne_top`); for an idempotent $\varepsilon$ outside exactly one maximal ideal, $R/(1-\varepsilon)$ is local (`isLocalRing_quotient_factor`).
-- source:
--   Auxiliary material of this formalization (henselian rings), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_61.hex_57.Def_WeilConjectures_Etale_HenselianFiniteIdem
import Definitions.hex_68.hex_01.Def_WeilConjectures_Etale_HenselianPair

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Local factors of a ring by idempotents -/

noncomputable section

open Polynomial IsLocalRing TensorProduct

namespace WeilConjectures.Etale.HenselPair

universe u v w

section Root

variable {A : Type u} [CommRing A] [HenselianLocalRing A] {B : Type v} [CommRing B] [Algebra A B]
  [Module.Finite A B]

lemma jacobson_bot_ne_top {R : Type*} [CommRing R] [Nontrivial R] :
    Ideal.jacobson (⊥ : Ideal R) ≠ ⊤ := by
  intro h
  have := (Ideal.mem_jacobson_bot.mp (h ▸ Submodule.mem_top : (1 : R) ∈ Ideal.jacobson ⊥)) (-1)
  rw [one_mul, neg_add_cancel] at this
  exact not_isUnit_zero this

lemma isLocalRing_quotient_factor {R : Type*} [CommRing R] {ε : R}
    (hmax : ∀ M₁ M₂ : Ideal R, M₁.IsMaximal → M₂.IsMaximal → ε ∉ M₁ → ε ∉ M₂ → M₁ = M₂)
    [Nontrivial (R ⧸ Ideal.span {1 - ε})] : IsLocalRing (R ⧸ Ideal.span {1 - ε}) := by
  let q := Ideal.Quotient.mk (Ideal.span {1 - ε})
  have hnot : ∀ M : Ideal (R ⧸ Ideal.span {1 - ε}), M.IsMaximal → ε ∉ M.comap q := by
    intro M hM hε
    have h1 : q (1 - ε) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have : q 1 ∈ M := by
      have := M.add_mem (show q (1 - ε) ∈ M from h1 ▸ M.zero_mem) hε
      rwa [← map_add, sub_add_cancel] at this
    exact hM.ne_top ((Ideal.eq_top_iff_one _).mpr (by rwa [map_one] at this))
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (R ⧸ Ideal.span {1 - ε})
  refine IsLocalRing.of_unique_max_ideal ⟨M, hM, fun M' hM' ↦ ?_⟩
  refine Ideal.comap_injective_of_surjective q Ideal.Quotient.mk_surjective
    (hmax _ _ (Ideal.comap_isMaximal_of_surjective q Ideal.Quotient.mk_surjective)
      (Ideal.comap_isMaximal_of_surjective q Ideal.Quotient.mk_surjective)
      (hnot M' hM') (hnot M hM))

end Root

end WeilConjectures.Etale.HenselPair


