-- Prove2me | solution 1 for QBehNSA.proposition_S2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:19:24.337689+00:00
-- url     : https://prove2.me/submissions/96d88cd0-06c7-4ed8-9915-a849d178da15

import Mathlib
import Theorems.hex_b3.hex_c0.Thm_QBehNSA_lemma_S1

open QBehNSA
/-- The arithmetic of the two spectral reflections `x ↦ 2 − x` and `x ↦ 2α − 2 − x`. -/
private lemma s2_formula1 (α : ℝ) (h1 : 1 < α) (j : ℕ) (hj : (j : ℝ) * (4 - 2 * α) = α) :
    ∃ m : ℕ, 3 ≤ m ∧ α = 2 - 2 / (m : ℝ) := by
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp at hj; linarith
    · exact h
  refine ⟨2 * j + 1, by omega, ?_⟩
  have hpos : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
  push_cast
  field_simp
  nlinarith [hj]

private lemma s2_formula2 (α : ℝ) (h1 : 1 < α) (j : ℕ)
    (hj : 2 * α - 2 - (j : ℝ) * (4 - 2 * α) = 0) :
    ∃ m : ℕ, 3 ≤ m ∧ α = 2 - 2 / (m : ℝ) := by
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp at hj; linarith
    · exact h
  refine ⟨2 * j + 2, by omega, ?_⟩
  have hpos : (0 : ℝ) < 2 * (j : ℝ) + 2 := by positivity
  push_cast
  field_simp
  nlinarith [hj]

private lemma s2_chain (S : Set ℝ) (α : ℝ) (h1 : 1 < α) (h2 : α < 2) (hne : S.Nonempty)
    (hsub : ∀ x ∈ S, 0 ≤ x ∧ x ≤ α) (hR1 : ∀ x ∈ S, 0 < x → 2 - x ∈ S)
    (hR2 : ∀ x ∈ S, x < α → 2 * α - 2 - x ∈ S) :
    ∃ m : ℕ, 3 ≤ m ∧ α = 2 - 2 / (m : ℝ) := by
  set d : ℝ := 4 - 2 * α with hd
  have hdpos : 0 < d := by linarith
  -- descent
  have descent : ∀ n : ℕ, ∀ x ∈ S, x < n * d →
      0 ∈ S ∨ (α ∈ S ∧ ∃ k : ℕ, 2 - (x - k * d) = α) := by
    intro n
    induction n with
    | zero =>
      intro x hx hlt
      have := (hsub x hx).1
      simp at hlt
      linarith
    | succ n ih =>
      intro x hx hlt
      rcases eq_or_lt_of_le (hsub x hx).1 with h0 | hpos
      · left; rw [h0]; exact hx
      · have hy := hR1 x hx hpos
        rcases eq_or_lt_of_le (hsub _ hy).2 with hyα | hyα
        · right
          refine ⟨hyα ▸ hy, 0, ?_⟩
          simpa using hyα
        · have hz := hR2 _ hy hyα
          have hz' : 2 * α - 2 - (2 - x) = x - d := by rw [hd]; ring
          rw [hz'] at hz
          have hlt' : x - d < n * d := by push_cast at hlt; nlinarith
          rcases ih (x - d) hz hlt' with h | ⟨hα, k, hk⟩
          · left; exact h
          · right
            refine ⟨hα, k + 1, ?_⟩
            push_cast
            rw [← hk]; ring
  have descent' : ∀ x ∈ S, 0 ∈ S ∨ (α ∈ S ∧ ∃ k : ℕ, 2 - (x - k * d) = α) := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt (x / d)
    exact descent n x hx (by rw [div_lt_iff₀ hdpos] at hn; linarith)
  -- ascent from 0
  have ascent : 0 ∈ S → ∃ m : ℕ, 3 ≤ m ∧ α = 2 - 2 / (m : ℝ) := by
    intro h0
    have key : ∀ k : ℕ, ((k : ℝ) * d ∈ S) ∨
        (∃ j : ℕ, (j : ℝ) * d = α ∨ 2 * α - 2 - (j : ℝ) * d = 0) := by
      intro k
      induction k with
      | zero => left; simpa using h0
      | succ k ih =>
        rcases ih with hk | hj
        · rcases eq_or_lt_of_le (hsub _ hk).2 with hkα | hkα
          · right; exact ⟨k, Or.inl hkα⟩
          · have hw := hR2 _ hk hkα
            rcases eq_or_lt_of_le (hsub _ hw).1 with hw0 | hw0
            · right; exact ⟨k, Or.inr hw0.symm⟩
            · left
              have := hR1 _ hw hw0
              have e : 2 - (2 * α - 2 - (k : ℝ) * d) = ((k + 1 : ℕ) : ℝ) * d := by
                push_cast; rw [hd]; ring
              rw [e] at this
              exact this
        · right; exact hj
    obtain ⟨k, hk⟩ := exists_nat_gt (α / d)
    rcases key k with hmem | ⟨j, hj | hj⟩
    · have := (hsub _ hmem).2
      rw [div_lt_iff₀ hdpos] at hk
      linarith
    · exact s2_formula1 α h1 j (by rw [hd] at hj; exact hj)
    · exact s2_formula2 α h1 j (by rw [hd] at hj; exact hj)
  obtain ⟨x0, hx0⟩ := hne
  rcases descent' x0 hx0 with h0 | ⟨hα, -⟩
  · exact ascent h0
  · rcases descent' α hα with h0 | ⟨-, k, hk⟩
    · exact ascent h0
    · apply s2_formula2 α h1 k
      rw [hd] at hk
      linarith

/-- **Proposition S2 (A dimension-independent restriction).** arXiv:2609.18865v1,
Proposition S2, p. 6. If four orthogonal projections `P₁, …, P₄` on a nonzero complex Hilbert
space (any dimension, not necessarily separable; the projections need not commute) satisfy
`Σᵢ Pᵢ = α I` with `1 < α < 2`, then `α = 2 − 2/m` for an integer `m ≥ 3`. -/
theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (P : Fin 4 → H →L[ℂ] H) (hP : ∀ i, IsStarProjection (P i))
    (α : ℝ) (h1 : 1 < α) (h2 : α < 2) (hsum : ∑ i, P i = (α : ℂ) • (1 : H →L[ℂ] H)) :
    ∃ m : ℕ, 3 ≤ m ∧ α = 2 - 2 / (m : ℝ) := by
  set A := P 0 + P 1 with hA
  set B := P 2 + P 3 with hB
  have hBA : B = algebraMap ℂ (H →L[ℂ] H) (α : ℂ) - A := by
    rw [Algebra.algebraMap_eq_smul_one, ← hsum, Fin.sum_univ_four, hA, hB]
    abel
  have hspecB : ∀ z : ℂ, z ∈ spectrum ℂ B ↔ (α : ℂ) - z ∈ spectrum ℂ A := by
    intro z
    rw [hBA, ← spectrum.singleton_sub_eq]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rw [Set.mem_singleton_iff] at ha
      subst ha
      simpa using hb
    · intro h
      exact ⟨α, rfl, (α : ℂ) - z, h, by ring⟩
  have hnn : ∀ i, 0 ≤ P i := by
    intro i
    have h : P i = star (P i) * P i := by
      rw [(hP i).isSelfAdjoint.star_eq, (hP i).isIdempotentElem.eq]
    rw [h]
    exact star_mul_self_nonneg _
  have hA0 : 0 ≤ A := add_nonneg (hnn 0) (hnn 1)
  have hB0 : 0 ≤ B := add_nonneg (hnn 2) (hnn 3)
  have hAsa : IsSelfAdjoint A := (hP 0).isSelfAdjoint.add (hP 1).isSelfAdjoint
  have hreal : ∀ (T : H →L[ℂ] H) (x : ℝ), (x : ℂ) ∈ spectrum ℂ T → x ∈ spectrum ℝ T := by
    intro T x hx
    rw [← spectrum.algebraMap_mem_iff ℂ]
    exact hx
  set S : Set ℝ := {x : ℝ | (x : ℂ) ∈ spectrum ℂ A} with hS
  apply s2_chain S α h1 h2
  · obtain ⟨z, hz⟩ := (spectrum.nonempty A : (spectrum ℂ A).Nonempty)
    refine ⟨z.re, ?_⟩
    show ((z.re : ℝ) : ℂ) ∈ spectrum ℂ A
    rw [← hAsa.mem_spectrum_eq_re hz]
    exact hz
  · intro x hx
    have hx : (x : ℂ) ∈ spectrum ℂ A := hx
    refine ⟨spectrum_nonneg_of_nonneg hA0 (hreal A x hx), ?_⟩
    have hBx : ((α - x : ℝ) : ℂ) ∈ spectrum ℂ B := by
      rw [hspecB]
      push_cast
      simpa using hx
    have := spectrum_nonneg_of_nonneg hB0 (hreal B _ hBx)
    linarith
  · intro x hx hpos
    have hx : (x : ℂ) ∈ spectrum ℂ A := hx
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hA0 (hreal A x hx)
    have hxα : x ≤ α := by
      have hBx : ((α - x : ℝ) : ℂ) ∈ spectrum ℂ B := by
        rw [hspecB]; push_cast; simpa using hx
      have := spectrum_nonneg_of_nonneg hB0 (hreal B _ hBx)
      linarith
    exact lemma_S1 (P 0) (P 1) (hP 0) (hP 1) x hpos (by linarith) hx
  · intro x hx hlt
    have hx : (x : ℂ) ∈ spectrum ℂ A := hx
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hA0 (hreal A x hx)
    have hBx : ((α - x : ℝ) : ℂ) ∈ spectrum ℂ B := by
      rw [hspecB]; push_cast; simpa using hx
    have h3 := lemma_S1 (P 2) (P 3) (hP 2) (hP 3) (α - x) (by linarith) (by linarith) hBx
    rw [hspecB] at h3
    show ((2 * α - 2 - x : ℝ) : ℂ) ∈ spectrum ℂ A
    convert h3 using 1
    push_cast
    ring
