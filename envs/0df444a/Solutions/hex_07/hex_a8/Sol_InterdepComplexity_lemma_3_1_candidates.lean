-- Prove2me | solution 1 for InterdepComplexity.lemma_3_1_candidates
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:43:30.422363+00:00
-- url     : https://prove2.me/submissions/92d20b77-4a60-4353-887b-0071a4aced93

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios

namespace InterdepComplexity.L31
open InterdepComplexity

theorem aux {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (ρ : Fin n → Profile n k → ℝ) (σ : SignalOrders n k) :
    ∃ x ∈ detTruthful σ, ratioD ρ x = optD ρ σ ∧ ∃ i s, optD ρ σ = 1 / ρ i s := by
  classical
  -- every deterministic truthful rule has ratio `1/ρ_i(s)` for some `i, s`
  have hval : ∀ x ∈ detTruthful σ, ∃ i s, ratioD ρ x = 1 / ρ i s := by
    intro x hx
    obtain ⟨⟨hnn, hsum, -⟩, hdet⟩ := hx
    have hsel : ∀ s, ∃ i, ∑ j, x j s * ρ j s = ρ i s := by
      intro s
      have : ∃ i, x i s = 1 := by
        by_contra h
        push Not at h
        have h0 : ∀ j, x j s = 0 := fun j => (hdet j s).resolve_right (h j)
        have := hsum s
        simp [h0] at this
      obtain ⟨i, hi⟩ := this
      refine ⟨i, ?_⟩
      have hz : ∀ j, j ≠ i → x j s = 0 := by
        intro j hj
        rcases hdet j s with h | h
        · exact h
        · exfalso
          have hle := Finset.add_le_sum (f := fun j => x j s) (fun l _ => hnn l s)
            (Finset.mem_univ j) (Finset.mem_univ i) hj
          rw [hsum s, h, hi] at hle
          norm_num at hle
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj, zero_mul])
        (fun h => absurd (Finset.mem_univ i) h), hi, one_mul]
    have : Nonempty (Profile n k) := ⟨fun _ => ⟨0, hk⟩⟩
    obtain ⟨s0, hs0⟩ := exists_eq_ciSup_of_finite (f := fun s => 1 / ∑ i, x i s * ρ i s)
    obtain ⟨i, hi⟩ := hsel s0
    exact ⟨i, s0, by unfold ratioD ratioV; rw [← hs0, hi]⟩
  -- the constant rule `x_0 ≡ 1` is deterministic and truthful
  let x0 : AllocRule n k := fun i _ => if i = ⟨0, hn⟩ then 1 else 0
  have hx0 : x0 ∈ detTruthful σ := by
    refine ⟨⟨fun i s => by simp only [x0]; split_ifs <;> norm_num, fun s => ?_,
      fun i r t t' _ => le_refl _⟩, fun i s => by simp only [x0]; split_ifs <;> simp⟩
    simp [x0]
  set S := ratioD ρ '' detTruthful σ with hS
  have hfin : S.Finite := by
    apply (Set.finite_range (fun p : Fin n × Profile n k => 1 / ρ p.1 p.2)).subset
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, s, h⟩ := hval x hx
    exact ⟨(i, s), h.symm⟩
  have hne : S.Nonempty := ⟨_, x0, hx0, rfl⟩
  obtain ⟨x, hx, hxe⟩ := hne.csInf_mem hfin
  refine ⟨x, hx, hxe, ?_⟩
  obtain ⟨i, s, h⟩ := hval x hx
  exact ⟨i, s, by unfold optD; rw [← hS, ← hxe, h]⟩

end InterdepComplexity.L31

open InterdepComplexity in
theorem solution {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (ρ : Fin n → Profile n k → ℝ) (σ : SignalOrders n k) :
    ∃ x ∈ detTruthful σ, ratioD ρ x = optD ρ σ ∧ ∃ i s, optD ρ σ = 1 / ρ i s :=
  InterdepComplexity.L31.aux hn hk ρ σ
