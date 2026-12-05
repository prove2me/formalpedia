-- Prove2me | Definitions.hex_be.hex_6d.Def_WeilConjectures_Etale_FiniteEtaleAlgebraSplitting
-- name    : WeilConjectures_Etale_FiniteEtaleAlgebraSplitting
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:41.024242+00:00
-- url     : https://prove2.me/theorems/be6d7456-61eb-5759-998f-c5a2c0cc051e
-- title:
--   Finite separable extensions with a unique embedding, and localizations
-- statement:
--   - A finite separable extension $L/K$ with at most one $K$-embedding into an algebraically closed field is trivial (`bijective_algebraMap_of_subsingleton`).
--   - If $a\in R$ is such that $a\,T\subseteq R$ (image) and every $c$ killed in $T$ is killed by a power of $a$, then $T[1/a]$ is the localization $R[1/a]$ (`isLocalization_away_of_smul`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a0.hex_19.Def_WeilConjectures_Etale_FiniteGeometricPoints

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite separable extensions with a unique embedding, and localizations -/

noncomputable section

open TensorProduct

namespace WeilConjectures.Etale

universe u

theorem bijective_algebraMap_of_subsingleton {K L Ω : Type*} [Field K] [Field L] [Field Ω]
    [IsAlgClosed Ω] [Algebra K L] [Algebra K Ω] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] (h : Subsingleton (L →ₐ[K] Ω)) :
    Function.Bijective (algebraMap K L) := by
  have h1 : Field.finSepDegree K L = Module.finrank K L :=
    Field.finSepDegree_eq_finrank_of_isSeparable K L
  have h2 : Field.finSepDegree K L = Nat.card (L →ₐ[K] Ω) :=
    Nat.card_congr (Field.embEquivOfIsAlgClosed K L Ω)
  have h3 : Nat.card (L →ₐ[K] Ω) ≤ 1 := by
    have : Finite (L →ₐ[K] Ω) := Finite.of_subsingleton
    exact Finite.card_le_one_iff_subsingleton.2 h
  have h4 : 0 < Module.finrank K L := Module.finrank_pos
  have hr : Module.finrank K L = 1 := by omega
  refine ⟨(algebraMap K L).injective, fun y ↦ ?_⟩
  have htop : (⊥ : Subalgebra K L) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one hr
  have hy : y ∈ (⊥ : Subalgebra K L) := htop ▸ Algebra.mem_top
  obtain ⟨x, hx⟩ := Algebra.mem_bot.1 hy
  exact ⟨x, hx⟩

section UniquePoint

variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T] [Module.Finite R T]
  [Algebra.Etale R T] {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]

end UniquePoint

set_option backward.isDefEq.respectTransparency false in

theorem isLocalization_away_of_smul {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] (a : R)
    (hS : ∀ t : T, ∃ c : R, a • t = algebraMap R T c)
    (hI : ∀ c : R, algebraMap R T c = 0 → ∃ n : ℕ, a ^ n * c = 0) :
    IsLocalization.Away a (Localization.Away (algebraMap R T a)) := by
  let L := Localization.Away (algebraMap R T a)
  have hL : ∀ x : R, algebraMap R L x = algebraMap T L (algebraMap R T x) := fun x ↦
    IsScalarTower.algebraMap_apply R T L x
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · rintro ⟨_, k, rfl⟩
    rw [hL, map_pow, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit _).pow k
  · intro z
    obtain ⟨t, ⟨_, k, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq
      (Submonoid.powers (algebraMap R T a)) z
    obtain ⟨c, hc⟩ := hS t
    refine ⟨(c, (⟨a ^ (k + 1), k + 1, rfl⟩ : Submonoid.powers a)), ?_⟩
    show IsLocalization.mk' L t (⟨_, k, rfl⟩ : Submonoid.powers (algebraMap R T a)) *
      algebraMap R L (a ^ (k + 1)) = algebraMap R L c
    rw [hL, hL, ← hc, map_pow, pow_succ, map_mul, ← mul_assoc, IsLocalization.mk'_spec_mk,
      Algebra.smul_def, map_mul, mul_comm]
  · intro x y hxy
    rw [hL, hL, ← sub_eq_zero, ← map_sub, ← map_sub] at hxy
    obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap R T a)) L _).1 hxy
    change algebraMap R T a ^ m * algebraMap R T (x - y) = 0 at hm
    rw [← map_pow, ← map_mul] at hm
    obtain ⟨n, hn⟩ := hI _ hm
    refine ⟨⟨a ^ (n + m), n + m, rfl⟩, ?_⟩
    change a ^ (n + m) * x = a ^ (n + m) * y
    rw [← sub_eq_zero, ← mul_sub, pow_add, mul_assoc, hn]

section Split

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
  [Algebra.Etale A B] {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra A Ω]

end Split

end WeilConjectures.Etale


