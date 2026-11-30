-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.delayedMeshFiniteAtomicRepresentation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:33:18.47603+00:00
-- url     : https://prove2.me/submissions/e3b93e5a-c2af-462f-8064-2f0b274a635e

import Theorems.hex_55.hex_2b.Thm_Kyprianou_Ch06_WorkerC1_delayedEpochPrefixCount
import Mathlib
open Set Filter
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false
theorem solution
    (x : Nat → WithTop NNReal) (d : NNReal) (hd : 0 < d)
    (hstep : ∀ i, x i + (d : WithTop NNReal) ≤ x (i+1))
    (b : NNReal) :
    ∃ U : Finset NNReal, (∀ u ∈ U, u ≤ b) ∧
      ∀ (t : NNReal), t ≤ b →
        (U.filter (fun u => u ≤ t)).card = {i : Nat | x i ≤ (t : WithTop NNReal)}.ncard ∧
        (∑' i : Nat, if x i ≤ (t : WithTop NNReal) then
          (if x i = ⊤ then 0 else Real.exp (-(((x i).untopD 0 : NNReal) : Real))) else 0) =
        ∑ u ∈ U.filter (fun u => u ≤ t), Real.exp (-(u : Real)) := by
  classical
  let N (t : NNReal) := {i : Nat | x i ≤ (t : WithTop NNReal)}.ncard
  let f (i : Nat) := (x i).untopD 0
  have hp := Kyprianou.Ch06.WorkerC1.delayedEpochPrefixCount x d hd hstep
  have hm : Monotone x := monotone_nat_of_le_succ fun i =>
    (le_add_of_nonneg_right (zero_le : 0 ≤ (d : WithTop NNReal))).trans (hstep i)
  have hfin (t : NNReal) (i : Nat) (hi : i < N t) : x i ≠ ⊤ :=
    ne_of_lt (((hp t i).mpr hi).trans_lt (WithTop.coe_lt_top t))
  have hcoe (t : NNReal) (i : Nat) (hi : i < N t) : (f i : WithTop NNReal) = x i := by
    obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp (hfin t i hi)
    rw [← hv]
    change (((x i).untopD 0 : NNReal) : WithTop NNReal) = _
    rw [← hv,WithTop.untopD_coe]
  have hstrict (t : NNReal) (i j : Nat) (hij : i < j) (hj : j < N t) : f i < f j := by
    have hi := hij.trans hj
    have hh := (hstep i).trans (hm (Nat.succ_le_of_lt hij))
    rw [← hcoe t i hi,← hcoe t j hj,← WithTop.coe_add] at hh
    have hle := WithTop.coe_le_coe.mp hh
    exact (lt_add_of_pos_right (f i) hd).trans_le hle
  have hInj (t : NNReal) : Set.InjOn f (↑(Finset.range (N t)) : Set Nat) := by
    intro i hi j hj he
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((ne_of_lt (hstrict t i j h hj')) he)
    · exact h
    · exact False.elim ((ne_of_lt (hstrict t j i h hi')) he.symm)
  let U := (Finset.range (N b)).image f
  refine ⟨U,?_,?_⟩
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    have hi' := Finset.mem_range.mp hi
    exact WithTop.coe_le_coe.mp ((hcoe b i hi').trans_le ((hp b i).mpr hi'))
  · intro t ht
    have hN : N t ≤ N b := by
      by_contra! hh
      exact (lt_irrefl _) ((hp b (N b)).mp (((hp t (N b)).mpr hh).trans (WithTop.coe_le_coe.mpr ht)))
    have hEq : U.filter (fun u => u ≤ t) = (Finset.range (N t)).image f := by
      ext u
      constructor
      · intro hu
        obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu).1
        have hi' := Finset.mem_range.mp hi
        have hle : x i ≤ (t : WithTop NNReal) := by
          rw [← hcoe b i hi',he]
          exact WithTop.coe_le_coe.mpr (Finset.mem_filter.mp hu).2
        exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr ((hp t i).mp hle),he⟩
      · intro hu
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
        have hi' := Finset.mem_range.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (hi'.trans_le hN),rfl⟩,
          WithTop.coe_le_coe.mp ((hcoe t i hi').trans_le ((hp t i).mpr hi'))⟩
    rw [hEq]
    constructor
    · rw [Finset.card_image_of_injOn (hInj t),Finset.card_range]
    · rw [tsum_eq_sum (s := Finset.range (N t))]
      · rw [Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro i hi
          have hi' := Finset.mem_range.mp hi
          rw [if_pos ((hp t i).mpr hi'),if_neg (hfin t i hi')]
        · exact hInj t
      · intro i hi
        rw [if_neg (fun h => hi (Finset.mem_range.mpr ((hp t i).mp h)))]
