-- Prove2me | solution 1 for UncrowdedColoring.proposition_4_6
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:38:46.928592+00:00
-- url     : https://prove2.me/submissions/7adef389-b5bb-4578-85a5-0e189bd3437e

import Mathlib
import Definitions.hex_5d.hex_a5.Def_UncrowdedColoring_IsUncrowded
import Definitions.hex_d9.hex_ac.Def_UncrowdedColoring_IsUniform
import Definitions.hex_a0.hex_34.Def_UncrowdedColoring_SatisfiesP
import Definitions.hex_bf.hex_ed.Def_UncrowdedColoring_fOne

open scoped Classical

open UncrowdedColoring

theorem solution (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) :
    ∃ d₀ : ℕ, ∀ d : ℝ, (d₀ : ℝ) ≤ d →
      ∀ (V : Type) (H : Hypergraph V) (U : Finset V), (U : Set V) = H.vertexSet →
        IsUniform H k → IsUncrowded H →
        ∀ L : V → Set ℕ,
          -- (C1)
          (∀ v ∈ H.vertexSet, (L v).Infinite ∨
            (1 + ε) * (((k : ℝ) - 1) * (d / Real.log d)) ^ (1 / ((k : ℝ) - 1)) ≤ ((L v).ncard : ℝ)) →
          -- (C2)
          (∀ v ∈ H.vertexSet, ∀ c ∈ L v,
            (({e | e ∈ H.edgeSet ∧ v ∈ e ∧ ∀ u ∈ e, c ∈ L u} : Set (Set V)).ncard : ℝ) ≤ d) →
          ∀ L₁ : V → Finset ℕ,
            (∀ v ∈ U, (L₁ v : Set ℕ) ⊆ L v ∧ (L₁ v).card = ⌈qSeq k ε d 1⌉₊) →
            IsRestrictionFamily U L₁ (fOne H U L₁) ∧
              SatisfiesP k ε d 1 U L₁ (fOne H U L₁) := by
  refine ⟨3, fun d hd V H U hU hunif hunc L _ hC2 L₁ hL₁ => ?_⟩
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : 1 < Real.log d := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith
  have hfam : IsRestrictionFamily U L₁ (fOne H U L₁) := by
    intro c _ e he
    simp only [fOne, Finset.mem_filter, Finset.mem_powerset] at he
    exact ⟨he.1, he.2.2⟩
  have hedge : ∀ e ∈ (unionHypergraph U L₁ (fOne H U L₁)).edgeSet, e ∈ H.edgeSet := by
    rintro e ⟨c, _, f, hf, rfl⟩
    simp only [fOne, Finset.mem_filter, Finset.mem_powerset] at hf
    exact hf.2.1
  refine ⟨hfam, ⟨le_rfl, ?_⟩, ⟨?_, ?_, ?_⟩, fun v hv => (hL₁ v hv).2, ?_⟩
  · -- 1 ≤ numSteps
    unfold numSteps eta
    rw [Nat.one_le_iff_ne_zero, Ne, Nat.ceil_eq_zero, not_le]
    have hll : 0 < Real.log (Real.log d) := Real.log_pos hlog
    have : 0 < ε / 6 * (1 - ε / 6) := by nlinarith
    positivity
  · intro e he
    have := hunif e (hedge e he)
    omega
  · intro r hr hr4 ⟨e, v, he, hv, hmem, hinc⟩
    exact hunc r hr hr4 ⟨e, v, he, hv, fun i => hedge _ (hmem i), hinc⟩
  · intro c _ c' _ _ e he e' he'
    simp only [fOne, Finset.mem_filter, Finset.mem_powerset] at he he'
    by_cases heq : e = e'
    · left
      refine ⟨heq, ?_⟩
      have := hunif _ he.2.1
      rwa [Set.ncard_coe_finset] at this
    · right
      by_contra hcard
      push_neg at hcard
      obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hcard
      rw [Finset.mem_inter] at ha hb
      apply hunc 2 le_rfl (by norm_num)
      have h2 : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      refine ⟨fun i => if i = 0 then (e : Set V) else e', fun i => if i = 0 then a else b, ?_, ?_, ?_, ?_⟩
      · have hne : (e : Set V) ≠ e' := fun h => heq (Finset.coe_injective h)
        intro i j hij
        rcases h2 i with rfl | rfl <;> rcases h2 j with rfl | rfl <;> simp_all
      · intro i j hij
        rcases h2 i with rfl | rfl <;> rcases h2 j with rfl | rfl <;> simp_all
      · intro i
        rcases h2 i with rfl | rfl
        · simpa using he.2.1
        · simpa [h10] using he'.2.1
      · intro i
        rcases h2 i with rfl | rfl
        · simp [h10, ha.1, ha.2]
        · simp [h10, h11, hb.1, hb.2]
  · intro v hv c hc ℓ hℓ hℓk
    have hcardk : ∀ e ∈ fOne H U L₁ c, e.card = k := by
      intro e he
      simp only [fOne, Finset.mem_filter, Finset.mem_powerset] at he
      have := hunif _ he.2.1
      rwa [Set.ncard_coe_finset] at this
    have hg : gammaSeq k ε d 1 = 0 := rfl
    have hb : betaSeq k ε d 1 = 1 := rfl
    have ht : tSeq k ε d 1 = d := rfl
    rw [hg, hb, ht]
    rcases Nat.lt_or_ge ℓ k with hlt | hge
    · have : ellDegree (fOne H U L₁ c) ℓ v = 0 := by
        unfold ellDegree edgesOfSizeAt
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he h
        have := hcardk e he
        omega
      rw [this]
      have hkl : k - ℓ ≠ 0 := by omega
      simp [hkl]
    · have hℓ' : ℓ = k := le_antisymm hℓk hge
      subst hℓ'
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_pow, mul_one, one_mul]
      have hvH : v ∈ H.vertexSet := by rw [← hU]; exact hv
      refine le_trans ?_ (hC2 v hvH c ((hL₁ v hv).1 hc))
      have hfin : ({e | e ∈ H.edgeSet ∧ v ∈ e ∧ ∀ u ∈ e, c ∈ L u} : Set (Set V)).Finite := by
        apply Set.Finite.subset (Set.Finite.powerset (Finset.finite_toSet U))
        intro e he
        rw [Set.mem_powerset_iff, hU]
        exact H.subset_vertexSet_of_mem_edgeSet he.1
      norm_cast
      unfold ellDegree
      rw [← Set.ncard_coe_finset]
      apply Set.ncard_le_ncard_of_injOn (fun e : Finset V => (e : Set V)) ?_ ?_ hfin
      · intro e he
        simp only [edgesOfSizeAt, fOne, Finset.coe_filter, Finset.mem_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at he
        refine ⟨he.1.2.1, by exact_mod_cast he.2.2, fun u hu => ?_⟩
        have hu' : u ∈ e := by exact_mod_cast hu
        exact (hL₁ u (he.1.1 hu')).1 (he.1.2.2 u hu')
      · intro a _ b _ hab
        exact Finset.coe_injective hab
