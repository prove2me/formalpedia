-- Prove2me | solution 1 for TDudley.exists_dudley_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:06:19.591768+00:00
-- url     : https://prove2.me/submissions/e15bab46-cbd0-494e-ad6a-55928070660a

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_4a.hex_b8.Thm_TDudley_IsSubsetENet_exists_near
import Theorems.hex_e1.hex_bc.Thm_TDudley_exists_minimal_covering_of_finite_covering

set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley
namespace TDudley
theorem _root_.solution
  {α : Type*} [PseudoMetricSpace α]
  {T : Set α} {U : Set α}
  (hU_subset : U ⊆ T)
  (hU_finite : U.Finite)
  (D : ℝ) (δ : ℝ)
  (L : ℕ)
  (epsilon : ℕ → ℝ)
  (h_L_def : L = Nat.ceil (Real.logb 2 (D / δ)))
  (h_finite_covering : ∀ m < L, ∃ u, u.Finite ∧ IsSubsetENet T u (epsilon m))
  : ∃ (U_seq : ℕ → Set α) (pi_map : ℕ → α → α),
    (∀ m, (U_seq m).Finite) ∧
    (∀ m, U_seq m ⊆ T) ∧
    (U_seq L = U) ∧
    (∀ m < L, (U_seq m).ncard = subsetENetCard T (epsilon m)) ∧
    (∀ m < L, IsSubsetENet T (U_seq m) (epsilon m)) ∧
    (∀ m < L, ∀ u ∈ U_seq (m + 1), pi_map m u ∈ U_seq m ∧ dist u (pi_map m u) ≤ epsilon m) := by
      have h_chain_construction : ∀ m < L, ∃ U_seq : (m : ℕ) → Set α, (∀ m < L, (U_seq m).Finite ∧ IsSubsetENet T (U_seq m) (epsilon m) ∧ (U_seq m).ncard = subsetENetCard T (epsilon m)) ∧ U_seq m ⊆ T ∧ U_seq L = U := by
        intro m hm;
        have hU_seq : ∀ m < L, ∃ U_seq : Set α, U_seq.Finite ∧ IsSubsetENet T U_seq (epsilon m) ∧ U_seq.ncard = subsetENetCard T (epsilon m) := by
          exact fun m a => exists_minimal_covering_of_finite_covering (h_finite_covering m a);
        choose! U_seq hU_seq using hU_seq;
        use fun n => if n = L then U else U_seq n;
        simp +zetaDelta at *;
        exact ⟨ fun n hn => by rw [ if_neg ( ne_of_lt hn ) ] ; exact hU_seq n hn, by rw [ if_neg ( ne_of_lt hm ) ] ; exact hU_seq m hm |>.2.1.1 ⟩;
      cases' L with L L;
      · exact ⟨ fun _ => U, fun _ => id, fun _ => hU_finite, fun _ => hU_subset, rfl, by norm_num, by norm_num, by norm_num ⟩;
      · obtain ⟨ U_seq, hU_seq₁, hU_seq₂, hU_seq ⟩ := h_chain_construction L ( Nat.lt_succ_self L );
        use fun m => if m < L + 1 then U_seq m else U_seq (L + 1);
        have h_pi_map : ∀ m < L + 1, ∀ u ∈ U_seq (m + 1), ∃ v ∈ U_seq m, dist u v ≤ epsilon m := by
          intro m hm u hu
          have h_cover : IsSubsetENet T (U_seq m) (epsilon m) := by
            exact hU_seq₁ m hm |>.2.1;
          have := IsSubsetENet.exists_near h_cover (by
            by_cases hm' : m + 1 < L + 1;
            · exact hU_seq₁ _ hm' |>.2.1.1 hu;
            · have hm_eq : m = L := by omega
              rw [hm_eq, hU_seq] at hu
              exact hU_subset hu );
          exact this;
        choose! pi_map hpi_map using h_pi_map;
        use fun m u => if hm : m < L + 1 then pi_map m u else u;
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro m
          by_cases hm : m < L + 1
          · simpa [Nat.lt_succ_iff, hm] using (hU_seq₁ m hm).1
          · have hm_le : ¬m ≤ L := by simpa [Nat.lt_succ_iff] using hm
            simpa [Nat.lt_succ_iff, hm_le, hU_seq] using hU_finite
        · intro m
          by_cases hm : m < L + 1
          · simpa [Nat.lt_succ_iff, hm] using (hU_seq₁ m hm).2.1.1
          · have hm_le : ¬m ≤ L := by simpa [Nat.lt_succ_iff] using hm
            simpa [Nat.lt_succ_iff, hm_le, hU_seq] using hU_subset
        · simp [hU_seq]
        · intro m hm
          simpa [Nat.lt_succ_iff, hm] using (hU_seq₁ m hm).2.2
        · intro m hm
          simpa [Nat.lt_succ_iff, hm] using (hU_seq₁ m hm).2.1
        · intro m hm u hu
          have hu_seq : u ∈ U_seq (m + 1) := by
            by_cases hm' : m + 1 < L + 1
            · simpa [Nat.lt_succ_iff, hm'] using hu
            · have hm_eq : m = L := by omega
              simpa [Nat.lt_succ_iff, hm_eq, hm'] using hu
          simpa [Nat.lt_succ_iff, hm] using hpi_map m hm u hu_seq
end TDudley
