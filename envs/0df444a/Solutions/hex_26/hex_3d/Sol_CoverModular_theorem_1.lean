-- Prove2me | solution 1 for CoverModular.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @ywei
-- created : 2026-12-03T20:20:19.098013+00:00
-- url     : https://prove2.me/submissions/ceee7507-1d57-4b1a-8718-ce7e43756316

import Theorems.hex_c2.hex_59.Thm_CoverModular_lemma_1
import Theorems.hex_5c.hex_14.Thm_CoverModular_display_9
import Theorems.hex_14.hex_8c.Thm_CoverModular_dual_feasible_alphaBar_betaBar
import Theorems.hex_7f.hex_3b.Thm_CoverModular_dual_objective_eq_two_f
import Definitions.hex_ea.hex_78.Def_CoverModular_IsCoverModular

open BipartiteMatchingHT.Delay CoverModular

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] [DecidableEq J] in
private theorem exists_optimal_flow (c : I → ℝ) (d : J → ℝ) (p : I → J → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ j, 0 ≤ d j) (S : Finset (I × J)) :
    ∃ x, IsOptimal c d p S x := by
  let feasible : Set (I → J → ℝ) := {x | (network c d S).Feasible x}
  let box : Set (I → J → ℝ) := {x | ∀ i j, x i j ∈ Set.Icc 0 (c i)}
  have evalContinuous (i : I) (j : J) : Continuous fun x : I → J → ℝ => x i j :=
    (continuous_apply j).comp (continuous_apply i)
  have boxCompact : IsCompact box :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  have subsetBox : feasible ⊆ box := by
    intro x hx i j
    exact ⟨hx.1 i j, (Finset.single_le_sum (f := x i)
      (fun j' _ => hx.1 i j') (Finset.mem_univ j)).trans (hx.2.2.1 i)⟩
  have feasibleClosed : IsClosed feasible := by
    unfold feasible Transportation.Feasible
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le continuous_const (evalContinuous i j)
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (evalContinuous i j) continuous_const
    · exact isClosed_iInter fun i =>
        isClosed_le (continuous_finsetSum _ fun j _ => evalContinuous i j) continuous_const
    · exact isClosed_iInter fun j =>
        isClosed_le (continuous_finsetSum _ fun i _ => evalContinuous i j) continuous_const
  have feasibleNonempty : feasible.Nonempty := by
    refine ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ _ => rfl, ?_, ?_⟩
    · simpa [network] using hc
    · simpa [network] using hd
  have profitContinuous : Continuous (profit p) := by
    unfold profit
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (evalContinuous i j)
  obtain ⟨x, hx, hmax⟩ := (boxCompact.of_isClosed_subset feasibleClosed subsetBox).exists_isMaxOn
    feasibleNonempty profitContinuous.continuousOn
  exact ⟨x, hx, fun _ hy => hmax hy⟩

theorem solution (c : I → ℝ) (d : J → ℝ) (p : I → J → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ j, 0 ≤ d j) (hp : ∀ i j, 0 ≤ p i j)
    (P : ℝ) (hP0 : 0 ≤ P) (hP : ∀ i j, p i j ≤ P) :
    (∀ (S T : Finset (I × J)) (x : I → J → ℝ), IsOptimal c d p S x →
      lpValue c d p (S ∪ T) ≤
          ∑ i, c i * alphaBar c p P x i + ∑ j, d j * betaBar d p P x j +
            ∑ a ∈ T \ S, min (c a.1) (d a.2) *
              max (p a.1 a.2 - alphaBar c p P x a.1 - betaBar d p P x a.2) 0 ∧
        ∑ i, c i * alphaBar c p P x i + ∑ j, d j * betaBar d p P x j +
            ∑ a ∈ T \ S, min (c a.1) (d a.2) *
              max (p a.1 a.2 - alphaBar c p P x a.1 - betaBar d p P x a.2) 0 ≤
          2 * lpValue c d p S + ∑ a ∈ T \ S, (lpValue c d p (insert a S) - lpValue c d p S)) ∧
    IsCoverModular 2 (lpValue c d p) := by
  have bounds (S T : Finset (I × J)) (x : I → J → ℝ) (hx : IsOptimal c d p S x) := by
    have hfeasible := dual_feasible_alphaBar_betaBar c d p hc hd hp P hP0 hP S x hx
    have h7 := lemma_1 c d p hc hd hp S T (alphaBar c p P x) (betaBar d p P x) hfeasible
    have hobj := dual_objective_eq_two_f c d p hc hd hp P hP0 hP S x hx
    have hsum := Finset.sum_le_sum (s := T \ S) fun a _ =>
      display_9 c d p hc hd hp P hP0 hP S x hx a.1 a.2
    exact And.intro h7 (add_le_add hobj.le hsum)
  refine ⟨bounds, by norm_num, ?_⟩
  intro S T
  obtain ⟨x, hx⟩ := exists_optimal_flow c d p hc hd S
  obtain ⟨h7, h8⟩ := bounds S T x hx
  exact sub_le_iff_le_add.mpr (by rw [add_comm]; exact h7.trans h8)
