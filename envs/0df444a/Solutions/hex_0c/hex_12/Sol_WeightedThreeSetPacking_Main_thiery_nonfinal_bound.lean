-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.thiery_nonfinal_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:44:08.624409+00:00
-- url     : https://prove2.me/submissions/73e9a38e-559d-49fd-9126-9560386c0a3f

import Theorems.hex_69.hex_86.Thm_WeightedThreeSetPacking_Main_nonfinal_decomposition
import Theorems.hex_18.hex_26.Thm_WeightedThreeSetPacking_Main_nonfinal_group_bound

open WeightedThreeSetPacking.Main
open scoped BigOperators

theorem solution {V : Type} [Fintype V] [DecidableEq V] (D : Analysis V)
    (hvalid : ValidAnalysis D) (hparameters : FixedParameters D)
    (hgirth : ((4 * s₀ + 2 : ℕ) : ℕ∞) < D.graph.egirth)
    (hlocal : SquareLocal D s₀) :
    slackSum D (layerClass D 1 ∪ layerClass D 2 ∪ layerClass D 3) ≥
      layerCredit D (layerClass D 1 ∪ layerClass D 2 ∪ layerClass D 3) +
      c * mass D (layerClass D 1) +
      (c - 3 * (1 - kappa 0)) * mass D (layerClass D 2) +
      (c - 3 * (1 - kappa 1)) * mass D (layerClass D 3) := by
  obtain ⟨groups, hdisj, hunion, hgr⟩ := nonfinal_decomposition D hvalid hparameters
  have hg4 : (4 : ℕ∞) < D.graph.egirth := by
    refine lt_of_le_of_lt ?_ hgirth
    have hs : 1 ≤ s₀ := by
      unfold s₀ layerExchangeRadius
      norm_num [Finset.sum_range_succ]
    have h4 : (4 : ℕ) ≤ 4 * s₀ + 2 := by omega
    exact_mod_cast h4
  have hb := fun G hG => nonfinal_group_bound D hvalid hparameters hg4 hlocal G (hgr G hG)
  have hpd : (groups : Set (Finset V)).PairwiseDisjoint id :=
    fun G hG G' hG' hne => hdisj G hG G' hG' hne
  have e1 : slackSum D (layerClass D 1 ∪ layerClass D 2 ∪ layerClass D 3) =
      ∑ G ∈ groups, slackSum D G := by
    unfold slackSum; rw [← hunion, Finset.sum_biUnion hpd]; rfl
  have e2 : layerCredit D (layerClass D 1 ∪ layerClass D 2 ∪ layerClass D 3) =
      ∑ G ∈ groups, layerCredit D G := by
    unfold layerCredit; rw [← hunion, Finset.sum_biUnion hpd]; rfl
  have em : ∀ k, layerClass D k ⊆ layerClass D 1 ∪ layerClass D 2 ∪ layerClass D 3 →
      mass D (layerClass D k) = ∑ G ∈ groups, mass D (G ∩ layerClass D k) := by
    intro k hk
    have hset : layerClass D k = groups.biUnion (fun G => G ∩ layerClass D k) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro hx
        have hx' := hk hx
        rw [← hunion, Finset.mem_biUnion] at hx'
        obtain ⟨G, hG, hxG⟩ := hx'
        exact ⟨G, hG, hxG, hx⟩
      · rintro ⟨G, -, -, hx⟩; exact hx
    unfold mass
    conv_lhs => rw [hset]
    rw [Finset.sum_biUnion]
    intro G hG G' hG' hne
    exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hdisj G hG G' hG' hne)
  rw [e1, e2, em 1 (fun x hx => by simp [hx]), em 2 (fun x hx => by simp [hx]),
    em 3 (fun x hx => by simp [hx]), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun G hG => hb G hG)
