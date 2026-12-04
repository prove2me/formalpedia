-- Prove2me | solution 1 for CrowdLastMile.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T21:30:32.778725+00:00
-- url     : https://prove2.me/submissions/51db5ca9-916e-43e5-a189-e66b1c3b17c4

import Mathlib
import Definitions.hex_40.hex_44.Def_CrowdLastMile_sumCheapest
import Definitions.hex_94.hex_6f.Def_CrowdLastMile_UK

open CrowdLastMile

/-- If every element of `S₀` costs at most every element outside it, `S₀` minimises the sum
over subsets of its size. -/
lemma CrowdLastMile_sum_le_of_cheap {pop : ℕ} (μ : Fin pop → ℝ) (S₀ S : Finset (Fin pop))
    (hcard : S.card = S₀.card) (hS₀ : ∀ b ∈ S₀, ∀ a ∉ S₀, μ b ≤ μ a) :
    ∑ i ∈ S₀, μ i ≤ ∑ i ∈ S, μ i := by
  have h1 := Finset.sum_sdiff (s₁ := S ∩ S₀) (s₂ := S₀) (f := μ) Finset.inter_subset_right
  have h2 := Finset.sum_sdiff (s₁ := S ∩ S₀) (s₂ := S) (f := μ) Finset.inter_subset_left
  have hc : (S₀ \ (S ∩ S₀)).card = (S \ (S ∩ S₀)).card := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right,
      Finset.card_sdiff_of_subset Finset.inter_subset_left, hcard]
  suffices h : ∑ i ∈ S₀ \ (S ∩ S₀), μ i ≤ ∑ i ∈ S \ (S ∩ S₀), μ i by linarith
  rcases (S \ (S ∩ S₀)).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.card_empty, Finset.card_eq_zero] at hc
    rw [he, hc]
  · obtain ⟨a, ha, hmin⟩ := (S \ (S ∩ S₀)).exists_min_image μ hne
    have haS₀ : a ∉ S₀ := by
      intro h; simp only [Finset.mem_sdiff, Finset.mem_inter] at ha; exact ha.2 ⟨ha.1, h⟩
    calc ∑ i ∈ S₀ \ (S ∩ S₀), μ i ≤ (S₀ \ (S ∩ S₀)).card • μ a :=
          Finset.sum_le_card_nsmul _ _ _ fun b hb => hS₀ b (Finset.mem_sdiff.1 hb).1 a haS₀
      _ = (S \ (S ∩ S₀)).card • μ a := by rw [hc]
      _ ≤ ∑ i ∈ S \ (S ∩ S₀), μ i := Finset.card_nsmul_le_sum _ _ _ hmin

theorem solution {pop : ℕ} (N : ℕ) (hN : 1 ≤ N) (hpop : N ≤ pop)
    (μk : Fin pop → ℝ) (σk γk : ℝ) (hμ : ∀ i, 0 ≤ μk i) (hσ : 0 < σk) (hγ : 0 ≤ γk) :
    (∀ S : Finset (Fin pop), S.card = N →
      IsGreatest (subsetAverages μk (fun _ => σk) γk N S)
        (((∑ i ∈ S, μk i) + γk * σk * Real.sqrt (N : ℝ)) / (N : ℝ))) ∧
    IsLeast
      {x | ∃ S : Finset (Fin pop), S.card = N ∧
        IsGreatest (subsetAverages μk (fun _ => σk) γk N S) x}
      ((sumCheapest μk N + γk * Real.sqrt (N : ℝ) * σk) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsqN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hNpos
  have part1 : ∀ S : Finset (Fin pop), S.card = N →
      IsGreatest (subsetAverages μk (fun _ => σk) γk N S)
        (((∑ i ∈ S, μk i) + γk * σk * Real.sqrt (N : ℝ)) / (N : ℝ)) := by
    intro S hS
    have hSne : S.Nonempty := by
      rw [← Finset.card_pos, hS]; omega
    constructor
    · -- the maximiser: raise each cost in `S` by `γσ/√N`
      refine ⟨fun i => if i ∈ S then μk i + γk * σk / Real.sqrt N else μk i, ⟨?_, ?_⟩, ?_⟩
      · intro i
        have : 0 ≤ γk * σk / Real.sqrt N := by positivity
        dsimp only
        split_ifs <;> linarith [hμ i]
      · intro I hI
        have hsum : ∑ i ∈ I, ((if i ∈ S then μk i + γk * σk / Real.sqrt N else μk i) - μk i)
            = ((I ∩ S).card : ℝ) * (γk * σk / Real.sqrt N) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_ite_mem]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
        have hIpos : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
        have hden : Real.sqrt (∑ i ∈ I, σk ^ 2) = Real.sqrt I.card * σk := by
          rw [Finset.sum_const, nsmul_eq_mul, Real.sqrt_mul hIpos.le, Real.sqrt_sq hσ.le]
        rw [hsum, hden, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
        -- |I ∩ S| / √N ≤ √|I|
        have hc1 : ((I ∩ S).card : ℝ) ≤ I.card := by
          exact_mod_cast Finset.card_le_card Finset.inter_subset_left
        have hc2 : ((I ∩ S).card : ℝ) ≤ N := by
          rw [← hS]; exact_mod_cast Finset.card_le_card Finset.inter_subset_right
        have key : ((I ∩ S).card : ℝ) ≤ Real.sqrt I.card * Real.sqrt N := by
          rw [← Real.sqrt_mul hIpos.le]
          apply Real.le_sqrt_of_sq_le
          rw [sq]
          exact mul_le_mul hc1 hc2 (by positivity) (by positivity)
        have hγσ : 0 ≤ γk * σk := by positivity
        calc ((I ∩ S).card : ℝ) * (γk * σk / Real.sqrt N)
            = ((I ∩ S).card : ℝ) / Real.sqrt N * (γk * σk) := by ring
          _ ≤ Real.sqrt I.card * (γk * σk) := by
              apply mul_le_mul_of_nonneg_right _ hγσ
              rw [div_le_iff₀ hsqN]; exact key
          _ = γk * (Real.sqrt I.card * σk) := by ring
      · simp only
        congr 1
        rw [Finset.sum_congr rfl fun i hi => if_pos hi, Finset.sum_add_distrib, Finset.sum_const, hS,
          nsmul_eq_mul]
        field_simp
        linear_combination (-(γk * σk)) * Real.mul_self_sqrt hNpos.le
    · rintro x ⟨K, ⟨_, hK⟩, rfl⟩
      simp only
      apply div_le_div_of_nonneg_right _ hNpos.le
      have h := hK S hSne
      have hden : Real.sqrt (∑ i ∈ S, σk ^ 2) = σk * Real.sqrt N := by
        rw [Finset.sum_const, nsmul_eq_mul, hS, mul_comm, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq hσ.le]
      rw [hden, div_le_iff₀ (by positivity)] at h
      have h' := (abs_le.1 h).2
      rw [Finset.sum_sub_distrib] at h'
      linarith
  -- the cheapest `N` indices
  set σ := Tuple.sort μk
  have hmono : Monotone (μk ∘ σ) := Tuple.monotone_sort μk
  let e : Fin N ↪ Fin pop := ⟨fun i => σ (Fin.castLE hpop i), fun i j h => by
    simpa [Fin.castLE_inj] using σ.injective h⟩
  let S₀ : Finset (Fin pop) := Finset.univ.map e
  have hcard : S₀.card = N := by simp [S₀]
  have hsc : sumCheapest μk N = ∑ i ∈ S₀, μk i := by
    have hsort : (Finset.univ.val.map μk).sort (· ≤ ·) = List.ofFn (μk ∘ σ) := by
      apply List.Perm.eq_of_sortedLE
      · exact (Multiset.pairwise_sort _ _).sortedLE
      · exact hmono.sortedLE_ofFn
      · rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Fin.univ_val_map, ← Multiset.map_map]
        rw [show Multiset.map σ Finset.univ.val = Finset.univ.val by simp]
    unfold sumCheapest
    rw [hsort, ← Fin.ofFn_take_eq_take_ofFn hpop, List.sum_ofFn, Finset.sum_map]
    rfl
  have hcheap : ∀ b ∈ S₀, ∀ a ∉ S₀, μk b ≤ μk a := by
    intro b hb a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hb
    obtain ⟨k, rfl⟩ := σ.surjective a
    have hk : N ≤ k.val := by
      by_contra h
      exact ha (Finset.mem_map.2 ⟨⟨k.val, by omega⟩, Finset.mem_univ _, rfl⟩)
    have hik : Fin.castLE hpop i ≤ k := by
      rw [Fin.le_def]; simp; omega
    exact hmono hik
  have hval : (sumCheapest μk N + γk * Real.sqrt (N : ℝ) * σk) / (N : ℝ)
      = ((∑ i ∈ S₀, μk i) + γk * σk * Real.sqrt (N : ℝ)) / (N : ℝ) := by
    rw [hsc]; ring
  refine ⟨part1, ⟨S₀, hcard, hval ▸ part1 S₀ hcard⟩, ?_⟩
  rintro x ⟨S, hS, hx⟩
  rw [← (part1 S hS).unique hx, hval]
  apply div_le_div_of_nonneg_right _ hNpos.le
  linarith [CrowdLastMile_sum_le_of_cheap μk S₀ S (hS.trans hcard.symm) hcheap]
