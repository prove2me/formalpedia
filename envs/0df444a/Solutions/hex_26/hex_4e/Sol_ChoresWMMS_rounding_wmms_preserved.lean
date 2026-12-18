-- Prove2me | solution 1 for ChoresWMMS.rounding_wmms_preserved
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:40:39.136354+00:00
-- url     : https://prove2.me/submissions/7e788f65-a55f-4a30-b7f2-0ebb31d2c0bd

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS
namespace RWP

open Finset

variable {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]

theorem wmms_le_partition {X : Type} [Fintype X] [DecidableEq X] (I : Instance N X)
    (hw : ∀ j, 0 < I.w j) (i : N) (A : X → N) (c : ℝ)
    (h : ∀ j, I.cost i (bundle A j) ≤ c * I.w j) : WMMS I i ≤ I.w i * c := by
  unfold WMMS
  apply mul_le_mul_of_nonneg_left _ (hw i).le
  refine le_trans (Finset.inf'_le _ (Finset.mem_univ A)) ?_
  apply Finset.sup'_le
  intro j _
  rw [div_le_iff₀ (hw j)]; exact h j

theorem sum_bundles {X : Type} [Fintype X] [DecidableEq X] (I : Instance N X) (i : N)
    (A : X → N) : ∑ j, I.cost i (bundle A j) = I.cost i univ := by
  unfold Instance.cost bundle
  exact Finset.sum_fiberwise univ A (fun e => I.v i e)

theorem wmms_ge_avg {X : Type} [Fintype X] [DecidableEq X] (I : Instance N X)
    (hw : ∀ j, 0 < I.w j) (i : N) :
    I.w i * (I.cost i univ / ∑ l, I.w l) ≤ WMMS I i := by
  unfold WMMS
  apply mul_le_mul_of_nonneg_left _ (hw i).le
  apply Finset.le_inf'
  intro A _
  have hW : 0 < ∑ l, I.w l := Finset.sum_pos (fun l _ => hw l) univ_nonempty
  rw [div_le_iff₀ hW, ← sum_bundles I i A, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have := Finset.le_sup' (fun j => I.cost i (bundle A j) / I.w j) (Finset.mem_univ j)
  rw [div_le_iff₀ (hw j)] at this
  exact this

end RWP
end ChoresWMMS

open ChoresWMMS ChoresWMMS.RWP Finset in
theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (B : N → M → N)
    (hB : ∀ i, IsWMMSDefining I i (B i)) (qs : N → N → List ℕ)
    (hqs : IsRoundingCompensation I B qs) (i : N)
    (h2 : WMMS I i = I.w i * I.cost i univ / ∑ l, I.w l) :
    (roundValues I qs).cost i univ = I.cost i univ ∧
    WMMS (roundValues I qs) i = WMMS I i := by
  set J := roundValues I qs with hJ
  have hW : 0 < ∑ l, I.w l := Finset.sum_pos (fun l _ => hI.1 l) univ_nonempty
  have hJw : ∀ j, J.w j = I.w j := fun j => rfl
  -- total cost is preserved
  have htot : J.cost i univ = I.cost i univ := by
    unfold Instance.cost
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type]
    simp only [J, roundValues]
    have hin : ∀ x y : N, (∑ t : Fin (qs x y).length,
        (if x = i then wmax I / (2:ℝ) ^ ((qs x y).get t) else 0)) =
        if x = i then I.cost i (bundle (B i) y) -
          ∑ e ∈ bundle (B i) y, roundDownCost (wmax I) (I.v i e) else 0 := by
      intro x y
      split_ifs with hx
      · subst hx
        simp only [List.get_eq_getElem]
        rw [Fin.sum_univ_fun_getElem (qs x y) (fun q => wmax I / 2 ^ q)]
        exact (hqs x y).2
      · simp
    simp only [hin]
    have hin2 : ∀ x : N, (∑ y : N, if x = i then I.cost i (bundle (B i) y) -
          ∑ e ∈ bundle (B i) y, roundDownCost (wmax I) (I.v i e) else 0) =
        if x = i then ∑ y : N, (I.cost i (bundle (B i) y) -
          ∑ e ∈ bundle (B i) y, roundDownCost (wmax I) (I.v i e)) else 0 := by
      intro x; split_ifs <;> simp
    simp only [hin2, Finset.sum_ite_eq' univ i, Finset.mem_univ, if_true]
    rw [Finset.sum_sub_distrib]
    have hrd : ∑ y, ∑ e ∈ bundle (B i) y, roundDownCost (wmax I) (I.v i e) =
        ∑ e, roundDownCost (wmax I) (I.v i e) := by
      unfold bundle; exact Finset.sum_fiberwise univ (B i) _
    rw [hrd, sum_bundles I i (B i)]
    unfold Instance.cost; ring
  -- upper bound via the compensated partition
  have hle : WMMS J i ≤ WMMS I i := by
    have := wmms_le_partition J hI.1 i (fun x => match x with
      | Sum.inl e => B i e
      | Sum.inr ⟨(_, j), _⟩ => j) (WMMS I i / I.w i) (fun j => by
        unfold Instance.cost bundle
        rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma]
        rw [Finset.sum_eq_single (i, j)]
        · simp only [J, roundValues, if_true]
          simp only [List.get_eq_getElem]
          rw [Fin.sum_univ_fun_getElem (qs i j) (fun q => wmax I / 2 ^ q)]
          have hq := (hqs i j).2
          have hc : ∑ e, (if B i e = j then roundDownCost (wmax I) (I.v i e) else 0) =
              ∑ e ∈ bundle (B i) j, roundDownCost (wmax I) (I.v i e) := by
            unfold bundle; rw [Finset.sum_filter]
          rw [hc, hq]
          have := hB i j
          rw [div_le_iff₀ (hI.1 j)] at this
          linarith
        · rintro ⟨i', j'⟩ _ hne
          apply Finset.sum_eq_zero
          intro t _
          simp only [J, roundValues]
          by_cases hj : j' = j
          · subst hj
            have : i' ≠ i := fun h => hne (by rw [h])
            simp [this]
          · simp [hj]
        · simp)
    rw [hJw i, mul_div_cancel₀ _ (hI.1 i).ne'] at this
    exact this
  -- lower bound via averaging and property (2)
  have hge : WMMS I i ≤ WMMS J i := by
    have := wmms_ge_avg J (fun j => hI.1 j) i
    simp only [hJw] at this
    rw [htot] at this
    rw [h2]; rw [mul_div_assoc]; exact this
  exact ⟨htot, le_antisymm hle hge⟩
