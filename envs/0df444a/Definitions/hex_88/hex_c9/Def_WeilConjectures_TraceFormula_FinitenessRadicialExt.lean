-- Prove2me | Definitions.hex_88.hex_c9.Def_WeilConjectures_TraceFormula_FinitenessRadicialExt
-- name    : WeilConjectures_TraceFormula_FinitenessRadicialExt
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:29:17.699773+00:00
-- url     : https://prove2.me/theorems/88c9d352-2150-5320-b223-127e8941cacb
-- title:
--   Finite radicial extensions
-- statement:
--   For a finite radicial $R\to B$ of exponent the exponential characteristic: `specExt R B` is integral, surjective and universally injective; a uniform power lands in $R$ (`exists_pow_uniform`); in characteristic 0 it is an isomorphism.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fa.hex_67.Def_WeilConjectures_TraceFormula_FinitenessStratMain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite radicial extensions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

variable {R B : Type} [CommRing R] [IsDomain R] [CommRing B] [Algebra R B]

/-- The morphism `Spec B ⟶ Spec R` of an `R`-algebra `B`. -/
abbrev specExt (R B : Type) [CommRing R] [CommRing B] [Algebra R B] :
    Spec (.of B) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R B))

omit [IsDomain R] in
theorem isIntegralHom_spec (hE : IsFiniteRadicialExt R B (ringExpChar R)) :
    IsIntegralHom (specExt R B) := by
  have := hE.1
  exact IsIntegralHom.SpecMap_iff.2 fun x ↦ Algebra.IsIntegral.isIntegral x

omit [IsDomain R] in
theorem surjective_spec (hE : IsFiniteRadicialExt R B (ringExpChar R)) :
    Surjective (specExt R B) := by
  have := hE.1
  refine ⟨fun P ↦ ?_⟩
  have : P.asIdeal.IsPrime := P.isPrime
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := B) P.asIdeal ⊥
    (by
      intro x hx
      have : algebraMap R B x = 0 := hx
      rw [(injective_iff_map_eq_zero _).1 hE.2.1 x this]
      exact zero_mem _)
  exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext hQP⟩

lemma pow_injective_field {K : Type} [Field K] (f : R →+* K) (n : ℕ) :
    Function.Injective (fun x : K ↦ x ^ ringExpChar R ^ n) := by
  generalize hq : ringExpChar R = q
  have hR : ExpChar R q := ringExpChar.of_eq hq
  rcases hR with _ | ⟨hp⟩
  · intro a b h
    simpa only [one_pow, pow_one] using h
  · have : CharP K q := (CharP.charP_iff_prime_eq_zero hp).2 (by
      rw [← map_natCast f, CharP.cast_eq_zero, map_zero])
    have : ExpChar K q := ExpChar.prime hp
    exact (iterateFrobenius K q n).injective

theorem universallyInjective_spec (hE : IsFiniteRadicialExt R B (ringExpChar R)) :
    UniversallyInjective (specExt R B) := by
  refine ((tfae_universallyInjective (specExt R B)).out 0 1).2 ?_
  intro K _ a b h
  dsimp only at h
  rw [← Spec.map_preimage a, ← Spec.map_preimage b, ← Spec.map_comp, ← Spec.map_comp] at h
  rw [← Spec.map_preimage a, ← Spec.map_preimage b]
  congr 1
  have h' := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  apply CommRingCat.hom_ext
  ext x
  obtain ⟨n, r, hr⟩ := hE.2.2 x
  have hf : (Spec.preimage a).hom.comp (algebraMap R B) =
      (Spec.preimage b).hom.comp (algebraMap R B) := h'
  apply pow_injective_field ((Spec.preimage a).hom.comp (algebraMap R B)) n
  change (Spec.preimage a).hom x ^ _ = (Spec.preimage b).hom x ^ _
  rw [← map_pow, ← map_pow, ← hr]
  exact congrArg (fun φ : R →+* K ↦ φ r) hf

theorem exists_pow_uniform (hE : IsFiniteRadicialExt R B (ringExpChar R)) :
    ∃ N : ℕ, ∀ b : B, b ^ ringExpChar R ^ N ∈ (algebraMap R B).range := by
  generalize hq : ringExpChar R = q at hE ⊢
  have hR : ExpChar R q := ringExpChar.of_eq hq
  rcases hR with _ | ⟨hp⟩
  · refine ⟨0, fun b ↦ ?_⟩
    obtain ⟨n, hn⟩ := hE.2.2 b
    simpa only [one_pow, pow_one] using hn
  · have := hE.1
    have : ExpChar R q := ExpChar.prime hp
    have : CharP B q := charP_of_injective_algebraMap hE.2.1 _
    have : ExpChar B q := ExpChar.prime hp
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := B)
    choose n hn using hE.2.2
    refine ⟨s.sup n, fun b ↦ ?_⟩
    let S : Submodule R B :=
      { carrier := {b | iterateFrobenius B q (s.sup n) b ∈ (algebraMap R B).range}
        add_mem' := fun {x y} hx hy ↦ by
          simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢
          exact add_mem hx hy
        zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact zero_mem _
        smul_mem' := fun c x hx ↦ by
          simp only [Set.mem_ofPred_eq, Algebra.smul_def, map_mul] at hx ⊢
          refine mul_mem ⟨c ^ q ^ s.sup n, ?_⟩ hx
          rw [iterateFrobenius_def, map_pow] }
    have hgen : (s : Set B) ⊆ S := by
      intro x hx
      change iterateFrobenius B q (s.sup n) x ∈ (algebraMap R B).range
      rw [iterateFrobenius_def, ← Nat.add_sub_cancel' (Finset.le_sup (f := n) hx), pow_add,
        pow_mul]
      exact pow_mem (hn x) _
    have hb : b ∈ S := by
      have := Submodule.span_le.2 hgen
      rw [hs] at this
      exact this Submodule.mem_top
    have : iterateFrobenius B q (s.sup n) b ∈ (algebraMap R B).range := hb
    rwa [iterateFrobenius_def] at this

omit [IsDomain R] in

theorem isIso_spec_of_ringExpChar_eq_one (hE : IsFiniteRadicialExt R B (ringExpChar R))
    (h1 : ringExpChar R = 1) : IsIso (specExt R B) := by
  have hbij : Function.Bijective (algebraMap R B) := ⟨hE.2.1, fun b ↦ by
    obtain ⟨n, hn⟩ := hE.2.2 b
    rw [h1, one_pow, pow_one] at hn
    exact hn⟩
  have : IsIso (CommRingCat.ofHom (algebraMap R B)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hbij
  infer_instance

end WeilConjectures.TraceFormula.Finiteness


