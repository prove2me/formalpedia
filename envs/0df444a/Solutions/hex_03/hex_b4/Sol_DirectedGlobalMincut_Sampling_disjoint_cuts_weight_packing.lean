-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.disjoint_cuts_weight_packing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:22:07.679827+00:00
-- url     : https://prove2.me/submissions/a23b4dcf-d88f-4648-bce8-fad49baca003

import Mathlib
import Theorems.hex_93.hex_6d.Thm_DirectedGlobalMincut_Sampling_minimal_rooted_min_cuts_disjoint

open Classical
open DirectedGlobalMincut.Sampling
open BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) :
    (∀ F : Finset (Finset (Fin n)), (∀ S₁ ∈ F, ∀ S₂ ∈ F, S₁ ≠ S₂ → Disjoint S₁ S₂) →
      ∑ S ∈ F, ∑ e ∈ G.enteringArcs S, w e ≤ ∑ e, w e) ∧
    ∀ lam : ℝ, (∀ S, IsRootedMinimum G w r S → ∑ e ∈ G.enteringArcs S, w e = lam) →
      ((Finset.univ.filter (fun S : Finset (Fin n) => IsRootedMinimum G w r S ∧
        ∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S)).card : ℝ) * lam ≤ ∑ e, w e := by
  have gen : ∀ F : Finset (Finset (Fin n)), (∀ S₁ ∈ F, ∀ S₂ ∈ F, S₁ ≠ S₂ → Disjoint S₁ S₂) →
      ∑ S ∈ F, ∑ e ∈ G.enteringArcs S, w e ≤ ∑ e, w e := by
    intro F hF
    rw [← Finset.sum_biUnion]
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun e _ _ => hw e)
    · intro S₁ h₁ S₂ h₂ hne
      show Disjoint (G.enteringArcs S₁) (G.enteringArcs S₂)
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact Finset.disjoint_left.1 (hF S₁ h₁ S₂ h₂ hne) (Finset.mem_filter.1 he1).2.2
        (Finset.mem_filter.1 he2).2.2
  refine ⟨gen, fun lam hmin => ?_⟩
  set M := Finset.univ.filter (fun S : Finset (Fin n) => IsRootedMinimum G w r S ∧
        ∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S) with hM
  have h := gen M (minimal_rooted_min_cuts_disjoint G r w hw).1
  have e : ∑ S ∈ M, ∑ e ∈ G.enteringArcs S, w e = ∑ S ∈ M, lam :=
    Finset.sum_congr rfl fun S hS => hmin S (Finset.mem_filter.1 hS).2.1
  rw [e, Finset.sum_const, nsmul_eq_mul] at h
  exact h
