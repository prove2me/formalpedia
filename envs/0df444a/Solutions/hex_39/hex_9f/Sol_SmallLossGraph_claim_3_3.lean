-- Prove2me | solution 1 for SmallLossGraph.claim_3_3
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T05:19:31.23771+00:00
-- url     : https://prove2.me/submissions/6d13ad22-ed59-4ce1-afa8-4911beae5be4

import Mathlib
import Definitions.hex_dc.hex_fb.Def_SmallLossGraph_Protocol
import Definitions.hex_7b.hex_15.Def_SmallLossGraph_Freezing

open scoped BigOperators

open SmallLossGraph

theorem solution {d : ℕ} (G : SimpleGraph (Fin d)) (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (γ : ℝ) (hγ : 0 < γ) :
    ∑ i ∈ propFrozen G p γ (γ / 3), p i ≤ 3 * ∑ i ∈ frozen0 G p γ, p i := by
  classical
  obtain ⟨γ', hγ'⟩ : ∃ γ' : ℝ, γ' = γ / 3 := ⟨_, rfl⟩
  rw [← hγ']
  have hγ'0 : 0 < γ' := by rw [hγ']; linarith
  have hUs : ∀ n, frozenBefore G p γ γ' (n + 2) = frozenBefore G p γ γ' (n + 1) ∪ propStep G p γ' (frozenBefore G p γ γ' (n + 1)) := fun n => rfl
  have hmono : Monotone (frozenBefore G p γ γ') := by
    apply monotone_nat_of_le_succ
    intro n
    rcases n with _ | n
    · intro x hx
      exact absurd (show x ∈ (∅ : Finset (Fin d)) from hx) (by simp)
    · intro x hx
      have h2 : x ∈ frozenBefore G p γ γ' (n + 2) := by
        rw [hUs n]
        exact Finset.mem_union_left _ hx
      exact h2
  have hsub : ∀ a b : ℕ, a ≤ b → ∀ x, x ∈ frozenBefore G p γ γ' (a) → x ∈ frozenBefore G p γ γ' (b) := fun a b hab x hx => hmono hab hx
  have hPex : ∀ i, i ∈ propFrozen G p γ γ' → ∃ m, i ∈ propStep G p γ' (frozenBefore G p γ γ' (m + 1)) := by
    intro i hi
    obtain ⟨k, hk1, hk⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact ⟨m, hk⟩
  choose! k hk using hPex
  have hps : ∀ (V : Finset (Fin d)) (i : Fin d), i ∈ propStep G p γ' V →
      i ∉ V ∧ ∑ j ∈ closedNbhd G i \ V, p j < γ' := fun V i h => (Finset.mem_filter.mp h).2
  have hF0 : ∀ j, j ∈ frozen0 G p γ ↔ ∑ i ∈ closedNbhd G j, p i < γ := fun j =>
    ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  have nbs : ∀ i j, j ∈ closedNbhd G i → i ∈ closedNbhd G j := by
    intro i j h
    rcases (Finset.mem_filter.mp h).2 with h1 | h1
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1.symm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h1.symm⟩
  have key1 : ∀ i ∈ propFrozen G p γ γ', 2 * γ' * p i ≤
      ∑ j ∈ (closedNbhd G i).filter (fun j => j ∈ frozenBefore G p γ γ' (k i + 1)), p i * p j := by
    intro i hi
    obtain ⟨hnot, hlt⟩ := hps _ i (hk i hi)
    have hi0 : i ∉ frozen0 G p γ := fun h => hnot (hsub 1 (k i + 1) (by omega) i h)
    have hge : γ ≤ ∑ j ∈ closedNbhd G i, p j := not_lt.mp (fun h => hi0 ((hF0 i).mpr h))
    have hsplit := Finset.sum_filter_add_sum_filter_not (closedNbhd G i)
      (fun j => j ∈ frozenBefore G p γ γ' (k i + 1)) p
    have hout : (∑ j ∈ (closedNbhd G i).filter (fun j => ¬ j ∈ frozenBefore G p γ γ' (k i + 1)), p j) ≤
        ∑ j ∈ closedNbhd G i \ frozenBefore G p γ γ' (k i + 1), p j :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => Finset.mem_sdiff.mpr (Finset.mem_filter.mp hj)) (fun j _ _ => hp j)
    rw [← Finset.mul_sum]
    have h2 : 2 * γ' ≤ ∑ j ∈ (closedNbhd G i).filter (fun j => j ∈ frozenBefore G p γ γ' (k i + 1)), p j := by
      linarith
    linarith [mul_le_mul_of_nonneg_right h2 (hp i)]
  obtain ⟨SP, hSP⟩ : ∃ SP : ℝ, SP = ∑ i ∈ propFrozen G p γ γ', p i := ⟨_, rfl⟩
  obtain ⟨SF, hSF⟩ : ∃ SF : ℝ, SF = ∑ i ∈ frozen0 G p γ, p i := ⟨_, rfl⟩
  have stepA : 2 * γ' * SP ≤ ∑ i ∈ propFrozen G p γ γ',
      ∑ j ∈ (closedNbhd G i).filter (fun j => j ∈ frozenBefore G p γ γ' (k i + 1)), p i * p j := by
    rw [hSP, Finset.mul_sum]
    exact Finset.sum_le_sum key1
  have swap : (∑ i ∈ propFrozen G p γ γ',
      ∑ j ∈ (closedNbhd G i).filter (fun j => j ∈ frozenBefore G p γ γ' (k i + 1)), p i * p j) =
      ∑ j ∈ (Finset.univ : Finset (Fin d)), ∑ i ∈ (propFrozen G p γ γ').filter
        (fun i => j ∈ closedNbhd G i ∧ j ∈ frozenBefore G p γ γ' (k i + 1)), p i * p j := by
    apply Finset.sum_comm'
    intro i j
    simp only [Finset.mem_filter, Finset.mem_univ, and_true]
  have hb : ∀ j : Fin d, (∑ i ∈ (propFrozen G p γ γ').filter
        (fun i => j ∈ closedNbhd G i ∧ j ∈ frozenBefore G p γ γ' (k i + 1)), p i * p j) ≤
      (if j ∈ frozen0 G p γ then γ * p j else 0) +
        (if j ∈ propFrozen G p γ γ' then γ' * p j else 0) := by
    intro j
    rw [← Finset.sum_mul]
    have h4 : 0 ≤ (if j ∈ propFrozen G p γ γ' then γ' * p j else 0) := by
      split_ifs
      · exact mul_nonneg hγ'0.le (hp j)
      · exact le_refl _
    by_cases hj0 : j ∈ frozen0 G p γ
    · rw [if_pos hj0]
      have h1 : (∑ i ∈ (propFrozen G p γ γ').filter
          (fun i => j ∈ closedNbhd G i ∧ j ∈ frozenBefore G p γ γ' (k i + 1)), p i) ≤
          ∑ i ∈ closedNbhd G j, p i :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => nbs i j (Finset.mem_filter.mp hi).2.1) (fun i _ _ => hp i)
      have h2 := (hF0 j).mp hj0
      have h3 := mul_le_mul_of_nonneg_right (show (∑ i ∈ (propFrozen G p γ γ').filter
          (fun i => j ∈ closedNbhd G i ∧ j ∈ frozenBefore G p γ γ' (k i + 1)), p i) ≤ γ by linarith) (hp j)
      linarith
    · rw [if_neg hj0, zero_add]
      by_cases hfro : ∃ n, j ∈ frozenBefore G p γ γ' (n)
      · obtain ⟨n, hn_eq⟩ : ∃ n, Nat.find hfro = n := ⟨_, rfl⟩
        have hn := Nat.find_spec hfro
        rw [hn_eq] at hn
        rcases n with _ | _ | m
        · exact absurd (show j ∈ (∅ : Finset (Fin d)) from hn) (by simp)
        · exact absurd (show j ∈ frozen0 G p γ from hn) hj0
        · have hn' : j ∈ frozenBefore G p γ γ' (m + 1) ∪ propStep G p γ' (frozenBefore G p γ γ' (m + 1)) := hn
          rcases Finset.mem_union.mp hn' with h | h
          · exfalso
            have := Nat.find_min' hfro h
            omega
          · have jP : j ∈ propFrozen G p γ γ' :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, m + 1, by omega, h⟩
            obtain ⟨_, hlt⟩ := hps _ j h
            rw [if_pos jP]
            have sub : (∑ i ∈ (propFrozen G p γ γ').filter
                (fun i => j ∈ closedNbhd G i ∧ j ∈ frozenBefore G p γ γ' (k i + 1)), p i) ≤
                ∑ i ∈ closedNbhd G j \ frozenBefore G p γ γ' (m + 1), p i := by
              apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hp i)
              intro i hi
              obtain ⟨hiP, hjN, hjU⟩ := Finset.mem_filter.mp hi
              have hle := Nat.find_min' hfro hjU
              rw [hn_eq] at hle
              have hiU := (hps _ i (hk i hiP)).1
              exact Finset.mem_sdiff.mpr ⟨nbs i j hjN,
                fun hc => hiU (hsub (m + 1) (k i + 1) (by omega) i hc)⟩
            exact mul_le_mul_of_nonneg_right (by linarith) (hp j)
      · have hz : (∑ i ∈ (propFrozen G p γ γ').filter
            (fun i => j ∈ closedNbhd G i ∧ j ∈ frozenBefore G p γ γ' (k i + 1)), p i) = 0 :=
          Finset.sum_eq_zero (fun i hi => absurd ⟨_, (Finset.mem_filter.mp hi).2.2⟩ hfro)
        rw [hz, zero_mul]
        exact h4
  have hsumb : (∑ j ∈ (Finset.univ : Finset (Fin d)),
      ((if j ∈ frozen0 G p γ then γ * p j else 0) +
        (if j ∈ propFrozen G p γ γ' then γ' * p j else 0))) = γ * SF + γ' * SP := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.univ_inter, ← Finset.mul_sum, ← Finset.mul_sum, hSF, hSP]
  have tot : 2 * γ' * SP ≤ γ * SF + γ' * SP := by
    rw [← hsumb]
    refine stepA.trans ?_
    rw [swap]
    exact Finset.sum_le_sum (fun j _ => hb j)
  rw [← hSP, ← hSF]
  rw [hγ'] at tot
  by_contra h
  push_neg at h
  nlinarith [mul_pos hγ (sub_pos.mpr h)]
