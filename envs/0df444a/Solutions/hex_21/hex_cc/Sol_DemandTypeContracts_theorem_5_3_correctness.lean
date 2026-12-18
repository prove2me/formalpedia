-- Prove2me | solution 1 for DemandTypeContracts.theorem_5_3_correctness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:24:25.785039+00:00
-- url     : https://prove2.me/submissions/acbb5b40-2e70-491f-9ece-1025dc090e59

import Theorems.hex_6b.hex_2b.Thm_DemandTypeContracts_lemma_5_2_forward

open scoped BigOperators

namespace DemandTypeContracts

namespace A1

/-- prices `M` on the first `k` coordinates and `Λ` on the rest -/
def twoLevel {n : ℕ} (M Λ : ℝ) (k : ℕ) : Price n := fun j => if j.val < k then M else Λ

theorem differ_succ {n : ℕ} (P : ℕ → Price n) (k : ℕ) (hk : k < n)
    (h : ∀ j : Fin n, j.val ≠ k → P k j = P (k + 1) j) :
    DifferInAtMostOneCoordinate (P k) (P (k + 1)) :=
  ⟨⟨k, hk⟩, fun j hj => h j (fun h' => hj (Fin.ext h'))⟩

/-- `∅` is demanded at all-`M` prices. -/
theorem empty_demanded {n : ℕ} (V : Cover n) (f : Valuation n) (hf : f ∈ demandType V)
    (M : ℝ) (hM : IsMaximumOn f ({S | S ∈ adjacentBundles V ∅ ∧ S ≠ ∅}) M) :
    IsDemanded f (fun _ => M) ∅ := by
  classical
  have hnn := hf.1
  have hM0 : 0 ≤ M := by
    obtain ⟨⟨S, -, hS⟩, -⟩ := hM
    rw [← hS]; exact hnn S
  set Λ : ℝ := M + ∑ S : Bundle n, |f S| with hΛ
  have hfΛ : ∀ S, f S ≤ Λ := fun S => by
    have := Finset.single_le_sum (f := fun S => |f S|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ S)
    have := le_abs_self (f S)
    have : 0 ≤ M := hM0
    linarith
  have hMΛ : M ≤ Λ := by
    have : 0 ≤ ∑ S : Bundle n, |f S| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have hcostge : ∀ (k : ℕ) (X : Bundle n), M * X.card ≤ bundleCost (twoLevel M Λ k) X := by
    intro k X
    unfold bundleCost twoLevel
    calc M * X.card = ∑ _j ∈ X, M := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun j _ => by split_ifs <;> linarith)
  have hstep : ∀ k, k ≤ n → IsDemanded f (twoLevel M Λ k) ∅ := by
    intro k
    induction k with
    | zero =>
      intro _ X
      unfold buyerUtility
      have hc : bundleCost (twoLevel M Λ 0 : Price n) X = Λ * X.card := by
        unfold bundleCost twoLevel
        simp [Finset.sum_const, mul_comm]
      rw [hc]
      simp only [bundleCost, Finset.sum_empty, sub_zero]
      by_cases hX : X = ∅
      · rw [hX]; simp
      · have h1 : (1 : ℝ) ≤ X.card := by
          exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hX)
        have := hfΛ X
        have := hnn ∅
        have hΛ0 : 0 ≤ Λ := le_trans hM0 hMΛ
        nlinarith
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      obtain ⟨T, hT, hTadj⟩ := lemma_5_2_forward V f hf _ _
        (differ_succ (fun k => (twoLevel M Λ k : Price n)) k (by omega) (fun j hj => by
          unfold twoLevel
          by_cases h1 : j.val < k
          · rw [if_pos h1, if_pos (by omega)]
          · rw [if_neg h1, if_neg (by omega)])) ∅ ih'
      by_cases hT0 : T = ∅
      · rw [hT0] at hT; exact hT
      · have hfT : f T ≤ M := hM.2 T ⟨hTadj, hT0⟩
        intro X
        have h1 := hT X
        have h2 : buyerUtility f (twoLevel M Λ (k + 1)) T ≤ f ∅ := by
          unfold buyerUtility
          have := hcostge (k + 1) T
          have hc1 : (1 : ℝ) ≤ T.card := by
            exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
          have := hnn ∅
          nlinarith
        have h3 : buyerUtility f (twoLevel M Λ (k + 1)) ∅ = f ∅ := by
          simp [buyerUtility, bundleCost]
        linarith
  have := hstep n le_rfl
  have heq : (twoLevel M Λ n : Price n) = fun _ => M := by
    funext j; simp [twoLevel, j.isLt]
  rw [heq] at this
  exact this

theorem stagedPrice_zero {n : ℕ} (p : Price n) (M : ℝ) : stagedPrice p M 0 = fun _ => M := by
  funext j; simp [stagedPrice]

theorem stagedPrice_n {n : ℕ} (p : Price n) (M : ℝ) : stagedPrice p M n = p := by
  funext j; simp [stagedPrice, j.isLt]

end A1

open A1 in
/-- Theorem 5.3 (1): every run of Algorithm 1 outputs a demanded bundle. -/
theorem algorithmOne_correct_aux :
    ∀ {n : ℕ}, 0 < n → ∀ (V : Cover n), IsDemandCover V →
      ∀ (f : Valuation n), f ∈ demandType V → ∀ (p : Price n),
        ∀ R : AlgorithmOneRun V f p, IsDemanded f p R.output := by
  intro n _ V _ f hf p R
  have hsub : facetNormals f ⊆ V := hf.2
  have key : ∀ k, k ≤ n → IsDemanded f (stagedPrice p R.M k) (R.trace k) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [stagedPrice_zero, R.initial]
      exact empty_demanded V f hf R.M R.maximum
    | succ k ih =>
      intro hk
      obtain ⟨T, hT, hTadj⟩ := lemma_5_2_forward V f hf _ _
        (differ_succ (fun k => stagedPrice p R.M k) k (by omega) (fun j hj => by
          unfold stagedPrice
          by_cases h1 : j.val < k
          · rw [if_pos h1, if_pos (by omega)]
          · rw [if_neg h1, if_neg (by omega)])) _ (ih (by omega))
      obtain ⟨-, hmax⟩ := R.step k (by omega)
      intro X
      exact le_trans (hT X) (hmax T hTadj)
  have := key n le_rfl
  rw [stagedPrice_n] at this
  exact this

end DemandTypeContracts

open DemandTypeContracts in
theorem solution :
    ∀ {n : ℕ}, 0 < n → ∀ (V : Cover n), IsDemandCover V →
      ∀ (f : Valuation n), f ∈ demandType V → ∀ (p : Price n),
        ∀ R : AlgorithmOneRun V f p, IsDemanded f p R.output :=
  algorithmOne_correct_aux
