-- Prove2me | solution 1 for GaloisQudits.Review.field_identities
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T03:53:05.869954+00:00
-- url     : https://prove2.me/submissions/5bf1d59a-1946-4b74-b820-e3cd337b5af4

import Mathlib
import Definitions.hex_4a.hex_88.Def_GaloisQudits_Review_FieldTrace

set_option autoImplicit false

open GaloisQudits.Review

theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] :
    (∀ A : ℕ, 1 ≤ A → ∀ η : Fin A → F, (∑ i, η i) ^ 2 = ∑ i, η i ^ 2) ∧
    (IsCyclic Fˣ ∧ Fintype.card Fˣ = Fintype.card F - 1 ∧
      ∃ μ : F, {η : F | η ≠ 0} = (fun i : ℕ => μ ^ i) '' Set.Icc 1 (Fintype.card F - 1)) ∧
    (∀ η : F, η ^ (Fintype.card F - 1) = if η ≠ 0 then 1 else 0) ∧
    (∀ η : F, η ^ Fintype.card F = η) := by
  have : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  have : ExpChar F 2 := ExpChar.prime Nat.prime_two
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hq1 : Fintype.card F - 1 ≠ 0 := by omega
  refine ⟨?_, ⟨inferInstance, Fintype.card_units F, ?_⟩, ?_, ?_⟩
  · intro A _ η
    exact sum_pow_char 2 Finset.univ η
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf g = Fintype.card F - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
    refine ⟨(g : F), ?_⟩
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
    constructor
    · intro hη
      have hu : Units.mk0 η hη ∈ Subgroup.zpowers g := hg _
      rw [← mem_powers_iff_mem_zpowers] at hu
      obtain ⟨n, hn⟩ := hu
      simp only at hn
      by_cases hm : n % (Fintype.card F - 1) = 0
      · refine ⟨Fintype.card F - 1, ⟨by omega, le_refl _⟩, ?_⟩
        have h1 : g ^ (Fintype.card F - 1) = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
        have h2 : g ^ n = 1 := by
          rw [← pow_mod_orderOf, hord, hm, pow_zero]
        have : Units.mk0 η hη = 1 := by rw [← hn, h2]
        have hη1 : η = 1 := by
          have := congrArg (fun u : Fˣ => (u : F)) this
          simpa using this
        rw [hη1, ← Units.val_pow_eq_pow_val, h1, Units.val_one]
      · refine ⟨n % (Fintype.card F - 1), ⟨Nat.one_le_iff_ne_zero.mpr hm,
          (Nat.mod_lt _ (by omega)).le⟩, ?_⟩
        rw [← Units.val_pow_eq_pow_val, ← hord, pow_mod_orderOf, hn, Units.val_mk0]
    · rintro ⟨i, _, rfl⟩
      exact pow_ne_zero _ g.ne_zero
  · intro η
    by_cases h : η = 0
    · simp [h, zero_pow hq1]
    · simp [h, FiniteField.pow_card_sub_one_eq_one η h]
  · intro η
    exact FiniteField.pow_card η

