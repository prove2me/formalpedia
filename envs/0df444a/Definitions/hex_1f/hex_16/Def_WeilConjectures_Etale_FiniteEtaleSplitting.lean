-- Prove2me | Definitions.hex_1f.hex_16.Def_WeilConjectures_Etale_FiniteEtaleSplitting
-- name    : WeilConjectures_Etale_FiniteEtaleSplitting
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:08:02.802962+00:00
-- url     : https://prove2.me/theorems/1f1624dd-335d-5da9-a969-401cb8aa429d
-- title:
--   A retraction cut out by an idempotent is an open immersion
-- statement:
--   Let $R\to S$ be an algebra and $\tau:S\to R$ an $R$-algebra retraction, $E\in S$ an idempotent with $\tau(z)=0\iff Ez=0$. Then $\operatorname{Spec}\tau:\operatorname{Spec}R\to\operatorname{Spec}S$ is an open immersion whose image is $\{\mathfrak p:E\notin\mathfrak p\}$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_be.hex_6d.Def_WeilConjectures_Etale_FiniteEtaleAlgebraSplitting
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A retraction cut out by an idempotent is an open immersion -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

section Retraction

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

lemma isOpenImmersion_spec_retraction (τ : S →ₐ[R] R) (E : S) (hE : IsIdempotentElem E)
    (hker : ∀ z, τ z = 0 ↔ E * z = 0) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom τ.toRingHom)) := by
  have hsurj : Function.Surjective τ := fun r ↦ ⟨algebraMap R S r, τ.commutes r⟩
  refine (isOpenImmersion_SpecMap_iff_of_surjective _ hsurj).2 ⟨1 - E, hE.one_sub, ?_⟩
  ext z
  rw [Ideal.mem_span_singleton', RingHom.mem_ker]
  change τ z = 0 ↔ _
  rw [hker]
  constructor
  · intro h
    exact ⟨z, by rw [mul_sub, mul_one, mul_comm, h, sub_zero]⟩
  · rintro ⟨w, rfl⟩
    rw [mul_comm w, ← mul_assoc, mul_sub, mul_one, hE.eq, sub_self, zero_mul]

lemma mem_range_comap_retraction_iff (τ : S →ₐ[R] R) (E : S) (hE : IsIdempotentElem E)
    (hker : ∀ z, τ z = 0 ↔ E * z = 0) (p : PrimeSpectrum S) :
    p ∈ Set.range (PrimeSpectrum.comap τ.toRingHom) ↔ E ∉ p.asIdeal := by
  have hsurj : Function.Surjective τ := fun r ↦ ⟨algebraMap R S r, τ.commutes r⟩
  rw [range_comap_of_surjective _ τ.toRingHom hsurj, PrimeSpectrum.mem_zeroLocus,
    SetLike.coe_subset_coe]
  have h1E : τ.toRingHom (1 - E) = 0 := (hker _).2 (by rw [mul_sub, mul_one, hE.eq, sub_self])
  constructor
  · intro h hE'
    have : (1 - E) ∈ p.asIdeal := h h1E
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by
      simpa using p.asIdeal.add_mem this hE'))
  · intro hE' z hz
    have hz' : E * z = 0 := (hker z).1 hz
    have : E * z ∈ p.asIdeal := by rw [hz']; exact p.asIdeal.zero_mem
    exact (p.isPrime.mem_or_mem this).resolve_left hE'

end Retraction

variable {X Y : Scheme.{u}}

end WeilConjectures.Etale


