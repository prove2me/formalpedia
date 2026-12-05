-- Prove2me | Definitions.hex_1c.hex_ec.Def_WeilConjectures_TraceFormula_FinitenessRadPushAlg
-- name    : WeilConjectures_TraceFormula_FinitenessRadPushAlg
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:55:04.727241+00:00
-- url     : https://prove2.me/theorems/1cec6f0e-04fa-5b81-8d56-543d11c5e765
-- title:
--   Purely inseparable finite ring maps
-- statement:
--   For $\beta:C\to D$ finite with $q^n$-th powers landing in $C$: a uniform exponent exists (`exists_pow_uniform_of_finite`); $q^n$-th powers are injective on fields of characteristic $q$; $\operatorname{Spec}\beta$ is finite when $\beta$ is a purely inseparable factor.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f4.hex_28.Def_WeilConjectures_Coherent_P1Charts
import Definitions.hex_c7.hex_03.Def_WeilConjectures_TraceFormula_FinitenessFiniteGeneric
import Definitions.hex_88.hex_c9.Def_WeilConjectures_TraceFormula_FinitenessRadicialExt
import Definitions.hex_34.hex_e8.Def_WeilConjectures_TraceFormula_FinitenessStratClosed
import Definitions.hex_48.hex_de.Def_WeilConjectures_TraceFormula_FinitenessStratCoprod
import Definitions.hex_a2.hex_e8.Def_WeilConjectures_TraceFormula_FinitenessStratGeneric
import Definitions.hex_fa.hex_67.Def_WeilConjectures_TraceFormula_FinitenessStratMain
import Definitions.hex_45.hex_d5.Def_WeilConjectures_TraceFormula_FinitenessStratSep

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Purely inseparable finite ring maps -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

universe u

set_option backward.isDefEq.respectTransparency.types false

section Alg

variable {C D : Type u} [CommRing C] [CommRing D]

theorem exists_pow_uniform_of_finite (β : C →+* D) (hf : β.Finite) (q : ℕ) [Fact q.Prime]
    [CharP D q] (hpow : ∀ d : D, ∃ n : ℕ, d ^ (q ^ n) ∈ Set.range β) :
    ∃ N : ℕ, ∀ d : D, d ^ (q ^ N) ∈ Set.range β := by
  let _ : Algebra C D := β.toAlgebra
  have : Module.Finite C D := hf
  have : ExpChar D q := ExpChar.prime Fact.out
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := C) (M := D)
  choose n hn using hpow
  refine ⟨s.sup n, fun b ↦ ?_⟩
  let S : Submodule C D :=
    { carrier := {b | iterateFrobenius D q (s.sup n) b ∈ β.range}
      add_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢
        exact add_mem hx hy
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact zero_mem _
      smul_mem' := fun c x hx ↦ by
        simp only [Set.mem_ofPred_eq, Algebra.smul_def, map_mul] at hx ⊢
        refine mul_mem ⟨c ^ q ^ s.sup n, ?_⟩ hx
        rw [iterateFrobenius_def, map_pow]
        rfl }
  have hgen : (s : Set D) ⊆ S := by
    intro x hx
    change iterateFrobenius D q (s.sup n) x ∈ β.range
    rw [iterateFrobenius_def, ← Nat.add_sub_cancel' (Finset.le_sup (f := n) hx), pow_add,
      pow_mul]
    obtain ⟨c, hc⟩ := hn x
    exact ⟨c ^ q ^ (s.sup n - n x), by rw [map_pow, hc]⟩
  have hb : b ∈ S := by
    have := Submodule.span_le.2 hgen
    rw [hs] at this
    exact this Submodule.mem_top
  have : iterateFrobenius D q (s.sup n) b ∈ β.range := hb
  rw [iterateFrobenius_def] at this
  exact this

lemma pow_injective_field_of_prime {K : Type*} [Field K] (f : C →+* K) {q : ℕ} (hq : q.Prime)
    (hq0 : (q : C) = 0) (n : ℕ) : Function.Injective (fun x : K ↦ x ^ q ^ n) := by
  have : CharP K q := (CharP.charP_iff_prime_eq_zero hq).2 (by rw [← map_natCast f, hq0, map_zero])
  have : ExpChar K q := ExpChar.prime hq
  have : Fact q.Prime := ⟨hq⟩
  exact (iterateFrobenius K q n).injective

end Alg

section Spec

variable {C D : CommRingCat.{u}} {β : C ⟶ D}

theorem isFinite_SpecMap_of_isPurelyInsepFactor (hβ : IsPurelyInsepFactor β) :
    IsFinite (Spec.map β) :=
  (IsFinite.SpecMap_iff _).mpr hβ.1

end Spec

end WeilConjectures.TraceFormula.Finiteness


