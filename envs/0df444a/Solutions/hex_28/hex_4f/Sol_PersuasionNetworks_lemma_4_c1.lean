-- Prove2me | solution 1 for PersuasionNetworks.lemma_4_c1
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-30T07:20:58.831131+00:00
-- url     : https://prove2.me/submissions/3c0175df-2ecb-4b47-b6e4-6ba2c3a2e457

import Mathlib
import Definitions.hex_f2.hex_c0.Def_PersuasionNetworks_OPT
import Definitions.hex_5b.hex_50.Def_PersuasionNetworks_Mechanism

open MeasureTheory ProbabilityTheory

open PersuasionNetworks

/-- The shifted solution of Lemma 4, "C1": add the slack `g(1) - ∑ z` of the first constraint at
`L = 𝒮` to the last component `z_K`. The objective depends only on `p`, which is unchanged. -/
noncomputable def zShift (μ : Measure ℝ) (𝒯 : Set ℝ) (K : ℕ) (z : ℕ → ℝ) : ℕ → ℝ :=
  fun k => if k = K then z k + (g μ 𝒯 1 - ∑ k' ∈ Finset.Icc 1 K, z k') else z k

/-- The slack of the first constraint at `L = 𝒮` of a feasible solution is nonnegative. -/
lemma gap_nonneg (μ : Measure ℝ) (𝒯 : Set ℝ) (K : ℕ) (b : ℕ → EReal) (p z : ℕ → ℝ)
    (hK : 1 ≤ K) (hfeas : IsFeasible μ 𝒯 K b p z) :
    0 ≤ g μ 𝒯 1 - ∑ k ∈ Finset.Icc 1 K, z k := by
  have hk' := hfeas.1 K (Finset.mem_Icc.mpr ⟨hK, le_rfl⟩)
  rw [hfeas.2.sum_eq_one] at hk'
  exact sub_nonneg.2 hk'

namespace P2MHole01_4cc42f9d
theorem solution (μ : Measure ℝ) (𝒯 : Set ℝ) (K : ℕ) (b : ℕ → EReal) (p z : ℕ → ℝ) (hK : (1 : ℕ) ≤ K)
  (hfeas : IsFeasible μ 𝒯 K b p z) : FirstConstraint μ 𝒯 K p (zShift μ 𝒯 K z) := by
  intro k' hk'
  by_cases hk'K : k' = K
  · -- `k' = K`: the sum over `Icc 1 K` picks up exactly the shift `g 1 - ∑ z`, so it
    -- becomes `∑ z + (g 1 - ∑ z) = g 1`, and the RHS is `g (∑ p) = g 1`.
    rw [hk'K]
    have hKmem : K ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hK, le_rfl⟩
    have h1 : ∀ k ∈ Finset.Icc 1 K,
        (zShift μ 𝒯 K z) k = z k + (if k = K then g μ 𝒯 1 - ∑ k' ∈ Finset.Icc 1 K, z k' else 0) := by
      intro k hk
      dsimp only [zShift]
      by_cases hkK : k = K
      · rw [if_pos hkK, if_pos hkK]
      · rw [if_neg hkK, if_neg hkK]
        ring
    have hsum : ∑ k ∈ Finset.Icc 1 K, (zShift μ 𝒯 K z) k = g μ 𝒯 1 := by
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
          Finset.sum_ite_eq_of_mem' (Finset.Icc 1 K) K _ hKmem]
      ring
    rw [hsum, hfeas.2.sum_eq_one]
  · -- `k' < K`: the shift only touches the component `K > k'`, so the sum is unchanged.
    have hk'lt : k' < K := by
      have h : k' ≤ K := (Finset.mem_Icc.mp hk').2
      omega
    have hne : ∀ k ∈ Finset.Icc 1 k', k ≠ K := by
      intro k hk h
      have h1 : k ≤ k' := (Finset.mem_Icc.mp hk).2
      omega
    have hsum' : ∑ k ∈ Finset.Icc 1 k', (zShift μ 𝒯 K z) k = ∑ k ∈ Finset.Icc 1 k', z k :=
      Finset.sum_congr rfl (fun k hk => by
        dsimp only [zShift]
        rw [if_neg (hne k hk)])
    rw [hsum']
    exact hfeas.1 k' hk'
end P2MHole01_4cc42f9d

-- riskiest
/-- Adding the slack to `z_K` preserves the first constraint of (OPT). -/
lemma firstConstraint_shifted (μ : Measure ℝ) (𝒯 : Set ℝ) (K : ℕ) (b : ℕ → EReal) (p z : ℕ → ℝ)
    (hK : 1 ≤ K) (hfeas : IsFeasible μ 𝒯 K b p z) :
    FirstConstraint μ 𝒯 K p (zShift μ 𝒯 K z) := by
  (first | exact P2MHole01_4cc42f9d.solution μ 𝒯 K b p z hK hfeas | (apply P2MHole01_4cc42f9d.solution <;> assumption))

namespace P2MHole02_2ee83553
theorem solution (μ : Measure ℝ) (𝒯 : Set ℝ) (K : ℕ) (b : ℕ → EReal) (p z : ℕ → ℝ)
  (hgap : (0 : ℝ) ≤ g μ 𝒯 (1 : ℝ) - ∑ k ∈ Finset.Icc (1 : ℕ) K, z k) (hfeas : IsFeasible μ 𝒯 K b p z) :
  LastConstraints K b p (zShift μ 𝒯 K z) := by
  rcases hfeas.2 with ⟨hl, hsum, hnn⟩
  refine ⟨fun k hk hbnz => ?_, hsum, hnn⟩
  dsimp [zShift]
  rcases eq_or_ne k K with (hK | hK)
  · rw [if_pos hK]
    exact (hl k hk hbnz).trans (le_add_of_nonneg_right hgap)
  · rw [if_neg hK]
    exact hl k hk hbnz
end P2MHole02_2ee83553

/-- Adding the slack to `z_K` preserves the last three constraints of (OPT). -/
lemma lastConstraints_shifted (μ : Measure ℝ) (𝒯 : Set ℝ) (K : ℕ) (b : ℕ → EReal) (p z : ℕ → ℝ)
    (hgap : 0 ≤ g μ 𝒯 1 - ∑ k ∈ Finset.Icc 1 K, z k) (hfeas : IsFeasible μ 𝒯 K b p z) :
    LastConstraints K b p (zShift μ 𝒯 K z) := by
  (first | exact P2MHole02_2ee83553.solution μ 𝒯 K b p z hgap hfeas | (apply P2MHole02_2ee83553.solution <;> assumption))

namespace P2MHole03_41547494
theorem solution (μ : Measure ℝ) (𝒯 : Set ℝ) (K : ℕ) (b : ℕ → EReal) (p z : ℕ → ℝ) (hK : (1 : ℕ) ≤ K)
  (hfeas : IsFeasible μ 𝒯 K b p z) :
  ∑ k ∈ Finset.Icc (1 : ℕ) K, zShift μ 𝒯 K z k = g μ 𝒯 (∑ k ∈ Finset.Icc (1 : ℕ) K, p k) := by
  set s := Finset.Icc (1 : ℕ) K
  set slack := g μ 𝒯 1 - ∑ k ∈ s, z k
  have hsum : ∑ k ∈ s, p k = 1 := hfeas.2.sum_eq_one
  have hsl : ∑ k ∈ s, zShift μ 𝒯 K z k = ∑ k ∈ s, (z k + (if k = K then slack else 0)) := by
    dsimp only [zShift]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring
  have hmem : K ∈ s := Finset.mem_Icc.mpr ⟨hK, le_rfl⟩
  have hite : ∑ k ∈ s, (if k = K then slack else 0) = slack := by
    calc
      _ = (if K = K then slack else 0) :=
        Finset.sum_eq_single K (fun k hk hne => by rw [if_neg hne])
          (fun hne => False.elim (hne hmem))
      _ = slack := by rw [if_pos rfl]
  rw [hsl, Finset.sum_add_distrib, hite, hsum]
  ring
end P2MHole03_41547494

/-- The shifted `z` makes the first constraint binding at `L = 𝒮` (C1 with the definition
unfolded): the sum of the `z'` over `[1..K]` equals `g` of the sum of the `p`. -/
lemma sum_zShift_eq_g (μ : Measure ℝ) (𝒯 : Set ℝ) (K : ℕ) (b : ℕ → EReal) (p z : ℕ → ℝ)
    (hK : 1 ≤ K) (hfeas : IsFeasible μ 𝒯 K b p z) :
    ∑ k ∈ Finset.Icc 1 K, (zShift μ 𝒯 K z) k = g μ 𝒯 (∑ k ∈ Finset.Icc 1 K, p k) := by
  (first | exact P2MHole03_41547494.solution μ 𝒯 K b p z hK hfeas | (apply P2MHole03_41547494.solution <;> assumption))

/-- **Proof of Lemma 4, "Proof C1 holds"**, Candogan, SSRN 3346144 (preprint), p.42. Starting with a feasible solution to
(OPT), another feasible solution that satisfies C1 and yields the same objective value can be
obtained. -/
theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (𝒯 : Set ℝ) (K : ℕ) (b : ℕ → EReal) (r : ℕ → ℝ)
    (hμ : IsState μ 𝒯) (hstep : IsStepPayoff 𝒯 K b r)
    (p z : ℕ → ℝ) (hfeas : IsFeasible μ 𝒯 K b p z) :
    ∃ p' z', IsFeasible μ 𝒯 K b p' z' ∧ C1 μ 𝒯 K p' z' ∧ objective K r p' = objective K r p := by
  have hK : 1 ≤ K := hstep.one_le
  have hgap : 0 ≤ g μ 𝒯 1 - ∑ k ∈ Finset.Icc 1 K, z k := gap_nonneg μ 𝒯 K b p z hK hfeas
  have hfc : FirstConstraint μ 𝒯 K p (zShift μ 𝒯 K z) := firstConstraint_shifted μ 𝒯 K b p z hK hfeas
  have hlc : LastConstraints K b p (zShift μ 𝒯 K z) := lastConstraints_shifted μ 𝒯 K b p z hgap hfeas
  have hbind : C1 μ 𝒯 K p (zShift μ 𝒯 K z) := by
    exact sum_zShift_eq_g μ 𝒯 K b p z hK hfeas
  refine ⟨p, zShift μ 𝒯 K z, ⟨?_, hbind, rfl⟩⟩
  exact ⟨hfc, hlc⟩
