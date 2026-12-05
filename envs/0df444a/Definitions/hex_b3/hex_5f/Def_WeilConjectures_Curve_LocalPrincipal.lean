-- Prove2me | Definitions.hex_b3.hex_5f.Def_WeilConjectures_Curve_LocalPrincipal
-- name    : WeilConjectures_Curve_LocalPrincipal
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:17.513103+00:00
-- url     : https://prove2.me/theorems/b35fab33-1d97-5c07-bf73-3fca73ab4e80
-- title:
--   Height-one primes of a Dedekind domain containing a nonzero element, and prime avoidance
-- statement:
--   In a Dedekind domain $B$: a nonzero element lies in only finitely many height-one primes; for a prime $P$ and finitely many height-one primes $v$ not contained in $P$, some $s\notin P$ lies in all of them; and $v\subseteq w$ for height-one primes iff $v=w$. These are steps towards the local principality of divisors.
-- source:
--   Auxiliary material of this formalization (commutative algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Height-one primes of a Dedekind domain containing a nonzero element, and prime avoidance -/

open IsDedekindDomain WithZero

namespace WeilConjectures.Curve

variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L]

omit [Field L] [Algebra B L] [IsFractionRing B L] in

lemma finite_mem_asIdeal {π : B} (hπ : π ≠ 0) :
    {v : HeightOneSpectrum B | π ∈ v.asIdeal}.Finite := by
  refine (HeightOneSpectrum.Support.finite B (K := FractionRing B)
    (algebraMap B (FractionRing B) π)⁻¹).subset fun v hv ↦ ?_
  simp only [Set.mem_ofPred_eq] at hv ⊢
  rw [HeightOneSpectrum.Support, Set.mem_ofPred_eq, map_inv₀,
    HeightOneSpectrum.valuation_of_algebraMap]
  have h1 := (HeightOneSpectrum.intValuation_lt_one_iff_mem v π).2 hv
  have h0 := HeightOneSpectrum.intValuation_ne_zero v π hπ
  exact one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 h0, h1⟩

omit [Field L] [Algebra B L] [IsFractionRing B L] in

lemma exists_mem_inf_not_mem {P : Ideal B} [hP : P.IsPrime] (R : Finset (HeightOneSpectrum B))
    (hR : ∀ v ∈ R, ¬ v.asIdeal ≤ P) : ∃ s, s ∉ P ∧ ∀ v ∈ R, s ∈ v.asIdeal := by
  have : ¬ R.inf HeightOneSpectrum.asIdeal ≤ P := fun h ↦ by
    obtain ⟨v, hv, hvP⟩ := (Ideal.IsPrime.inf_le' hP).1 h
    exact hR v hv hvP
  obtain ⟨s, hs, hsP⟩ := SetLike.not_le_iff_exists.1 this
  exact ⟨s, hsP, fun v hv ↦ Finset.inf_le (f := HeightOneSpectrum.asIdeal) hv hs⟩

omit [Field L] [Algebra B L] [IsFractionRing B L] in

lemma asIdeal_le_iff {v w : HeightOneSpectrum B} : v.asIdeal ≤ w.asIdeal ↔ v = w := by
  refine ⟨fun h ↦ HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top h), ?_⟩
  rintro rfl
  exact le_rfl

end WeilConjectures.Curve


