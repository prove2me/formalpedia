-- Prove2me | Definitions.hex_65.hex_7f.Def_ColomboGeneralK2_OddBSplineCollocation
-- name    : ColomboGeneralK2_OddBSplineCollocation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:49:44.640274+00:00
-- url     : https://prove2.me/theorems/657f0ab1-2a6b-4251-8a63-baa393b80415
-- title:
--   Odd BSpline Collocation
-- statement:
--   Definitions and structural lemmas for Odd BSpline Collocation, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Theorems.hex_5f.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_mergeOpenIndex_val
import Theorems.hex_26.hex_e0.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mergeOpenIndex
import Theorems.hex_b4.hex_73.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mono
import Theorems.hex_c9.hex_f7.Thm_ColomboGeneralK2_Odd_betaColumns_one
import Theorems.hex_0c.hex_4d.Thm_ColomboGeneralK2_Odd_betaColumns_zero
import Theorems.hex_64.hex_71.Thm_ColomboGeneralK2_Odd_betaConstant_one
import Theorems.hex_cd.hex_44.Thm_ColomboGeneralK2_Odd_betaConstant_two
import Theorems.hex_ea.hex_39.Thm_ColomboGeneralK2_Odd_betaConstant_zero
import Theorems.hex_a9.hex_a0.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_one
import Theorems.hex_38.hex_53.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_three
import Theorems.hex_0c.hex_3c.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_two
import Theorems.hex_e1.hex_26.Thm_ColomboGeneralK2_Odd_groupingSign_one
import Theorems.hex_07.hex_07.Thm_ColomboGeneralK2_Odd_groupingSign_three
import Theorems.hex_76.hex_a2.Thm_ColomboGeneralK2_Odd_groupingSign_two
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
import Theorems.hex_11.hex_bf.Thm_ColomboGeneralK2_Odd_knotAt_ge
import Theorems.hex_c9.hex_b0.Thm_ColomboGeneralK2_Odd_knotAt_lt
import Theorems.hex_04.hex_16.Thm_ColomboGeneralK2_Odd_pairWedge_betaColumns
import Theorems.hex_18.hex_a6.Thm_ColomboGeneralK2_Odd_splineOn_succ
import Theorems.hex_84.hex_de.Thm_ColomboGeneralK2_Odd_splineOn_zero
import Theorems.hex_7a.hex_30.Thm_ColomboGeneralK2_Odd_truncPow_of_nonpos
import Theorems.hex_f4.hex_3f.Thm_ColomboGeneralK2_Odd_truncPow_of_pos
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.mergeOpenIndex_val
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.openKnot_mergeOpenIndex
attribute [local simp] ColomboGeneralK2.Odd.betaColumns_one
attribute [local simp] ColomboGeneralK2.Odd.betaColumns_zero
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_one
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_two
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_zero
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_one
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_three
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_two
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_one
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_three
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_two
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.knotAt_ge
attribute [local simp] ColomboGeneralK2.Odd.knotAt_lt
attribute [local simp] ColomboGeneralK2.Odd.pairWedge_betaColumns
attribute [local simp] ColomboGeneralK2.Odd.splineOn_succ
attribute [local simp] ColomboGeneralK2.Odd.splineOn_zero
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_nonpos
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_pos
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply


set_option autoImplicit true
open scoped BigOperators
namespace ColomboGeneralK2.Odd
noncomputable section
def insertList (L : List ℝ) {n : Nat} [NeZero n] (K : Fin n → ℝ) :
    Fin (n + L.length) → ℝ :=
  match L with
  | [] => fun i => K ⟨(i : Nat), by simpa using i.isLt⟩
  | τ :: L' => fun i =>
      insertList L' (insertKnot K τ) ⟨(i : Nat), by
        have hi : (i : Nat) < n + L'.length + 1 := by
          have h := i.isLt
          change (i : Nat) < n + (L'.length + 1) at h
          omega
        omega⟩
def finCastLEOrderEmb {m n : Nat} (h : m ≤ n) : Fin m ↪o Fin n :=
  OrderEmbedding.ofStrictMono (Fin.castLE h) (by
    intro a b hab
    exact Fin.lt_iff_val_lt_val.mpr (by
      simpa [Fin.castLE] using Fin.lt_iff_val_lt_val.mp hab))
def refineList (L : List ℝ) {n : Nat} [NeZero n] (K : Fin n → ℝ) (k : Nat) :
    Matrix (Fin (n - k - 1)) (Fin (n + L.length - k - 1)) ℝ :=
  match L with
  | [] => fun i j => if (j : Nat) = (i : Nat) then 1 else 0
  | τ :: L' =>
      let R := refineList L' (insertKnot K τ) k
      let hrow : n - k ≤ (n + 1) - k - 1 := by omega
      let hcol : n + L'.length + 1 - k - 1 ≤ (n + 1) + L'.length - k - 1 := by omega
      ((refineMatrix K τ k * R.submatrix (finCastLEOrderEmb hrow) id).submatrix id (finCastLEOrderEmb hcol))
def sampleInsertions {m : Nat} (x : Fin (2 * m) → ℝ) : List ℝ :=
  (List.finRange (2 * m)).flatMap (fun r : Fin (2 * m) ↦
    List.replicate (m - 1) (x r))
def eqCount {n : Nat} (K : Fin n → ℝ) (τ : ℝ) : Nat :=
  (Finset.univ.filter (fun i : Fin n => K i = τ)).card
def finCastShuffleEmb {n m : Nat} (h : n = m) : Fin n ↪o Fin m :=
  OrderEmbedding.ofStrictMono (fun i => ⟨(i : Nat), by omega⟩) (by
    intro x y hxy
    exact Fin.lt_iff_val_lt_val.mpr (by simpa using Fin.lt_iff_val_lt_val.mp hxy))
theorem insertPos_add_eqCount_le_pred {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (τ : ℝ) (hlast : τ < knotAt K (n - 1)) :
    insertPos K τ + eqCount K τ ≤ n - 1 := by
  have hdis : Disjoint (Finset.univ.filter (fun i : Fin n => K i < τ))
      (Finset.univ.filter (fun i : Fin n => K i = τ)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 : K i < τ := (Finset.mem_filter.mp hi1).2
    have h2 : K i = τ := (Finset.mem_filter.mp hi2).2
    exact (ne_of_lt h1) h2
  have hunion : Finset.univ.filter (fun i : Fin n => K i < τ) ∪
      Finset.univ.filter (fun i : Fin n => K i = τ) =
      Finset.univ.filter (fun i : Fin n => K i ≤ τ) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro (⟨_, hlt⟩ | ⟨_, heq⟩)
      · exact ⟨Finset.mem_univ _, le_of_lt hlt⟩
      · exact ⟨Finset.mem_univ _, le_of_eq heq⟩
    · intro h
      rcases lt_or_eq_of_le h.2 with hlt | heq
      · exact Or.inl ⟨Finset.mem_univ _, hlt⟩
      · exact Or.inr ⟨Finset.mem_univ _, heq⟩
  have hcardU : (Finset.univ.filter (fun i : Fin n => K i ≤ τ)).card =
      (Finset.univ.filter (fun i : Fin n => K i < τ)).card +
        (Finset.univ.filter (fun i : Fin n => K i = τ)).card := by
    rw [← hunion]
    exact Finset.card_union_of_disjoint hdis
  have hsub : Finset.univ.filter (fun i : Fin n => K i ≤ τ) ⊆
      Finset.univ.erase ⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩ := by
    intro i hi
    rw [Finset.mem_erase]
    refine ⟨?hne, Finset.mem_univ _⟩
    intro hie
    have hiτ : K i ≤ τ := (Finset.mem_filter.mp hi).2
    have hKi : knotAt K (n - 1) ≤ τ := by
      rw [knotAt_lt K (n - 1) (Nat.sub_one_lt (NeZero.ne n))]
      rw [← hie]
      exact hiτ
    exact lt_irrefl τ (lt_of_lt_of_le hlast hKi)
  have hcardle : (Finset.univ.filter (fun i : Fin n => K i ≤ τ)).card ≤ n - 1 := by
    have hle' := Finset.card_le_card hsub
    simpa [Finset.card_erase_of_mem (Finset.mem_univ (⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩ : Fin n)), Fintype.card_fin] using hle'
  unfold insertPos eqCount
  exact (by simpa [hcardU] using hcardle)
lemma List_sum_finRange_map {n : Nat} (f : Fin n → Nat) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.finRange_succ]
      rw [List.map_cons, List.sum_cons]
      rw [List.map_map]
      change f 0 + ((List.finRange n).map (fun i => f (Fin.succ i))).sum = ∑ i, f i
      rw [ih (fun i : Fin n => f (Fin.succ i))]
      rw [Fin.sum_univ_succ]
lemma sampleInsertions_length {m : Nat} (x : Fin (2 * m) → ℝ) :
    (sampleInsertions x).length = 2 * m * (m - 1) := by
  unfold sampleInsertions
  rw [List.length_flatMap]
  have hmap : (List.finRange (2 * m)).map (fun r : Fin (2 * m) => (List.replicate (m - 1) (x r)).length) =
      (List.finRange (2 * m)).map (fun _ : Fin (2 * m) => m - 1) := by
    apply List.map_congr_left
    intro r _
    simp
  rw [hmap]
  rw [List_sum_finRange_map (fun _ : Fin (2 * m) => m - 1)]
  simp
noncomputable def fineKnotVector {m : Nat} (D : TwoFanData m) (x : Fin (2 * m) → ℝ) :
    Fin (4 * m - 2 + 2 * m * (m - 1)) → ℝ := by
  letI : NeZero (4 * m - 2) := ⟨by have hm := D.hm; omega⟩
  exact fun i => insertList (sampleInsertions x) D.openKnot ⟨(i : Nat), by
    have hlen := sampleInsertions_length x
    omega⟩
noncomputable def fineSampleAnchor {m : Nat} (D : TwoFanData m) (x : Fin (2 * m) → ℝ)
    (r : Fin (2 * m)) : Nat := by
  letI : NeZero (4 * m - 2) := ⟨by have hm := D.hm; omega⟩
  exact insertPos D.openKnot (x r) + (r : Nat) * (m - 1)
noncomputable def fineSampleEqCount {m : Nat} (D : TwoFanData m) (x : Fin (2 * m) → ℝ)
    (r : Fin (2 * m)) : Nat := by
  letI : NeZero (4 * m - 2) := ⟨by have hm := D.hm; omega⟩
  exact eqCount D.openKnot (x r)
theorem knotAt_openKnot_last {m : Nat} (D : TwoFanData m) [inst : NeZero (4 * m - 2)] :
    knotAt D.openKnot (4 * m - 3) = D.rightAnchor := by
  letI : NeZero (4 * m - 2) := ⟨by have hm := D.hm; omega⟩
  rw [knotAt_lt D.openKnot (4 * m - 3) (by have hm := D.hm; omega)]
  simp only [TwoFanData.openKnot]
  have hm := D.hm
  by_cases h1 : 4 * m - 3 < m - 1
  · exfalso; omega
  · by_cases h2 : 4 * m - 3 < 3 * m - 1
    · exfalso; omega
    · simp [h1, h2]
noncomputable def fineSelectorVal {m : Nat} (D : TwoFanData m) (x : Fin (2 * m) → ℝ)
    (r : Fin (2 * m)) : Nat :=
  fineSampleAnchor D x r + fineSampleEqCount D x r
noncomputable def fineSelectorPos {m : Nat} (D : TwoFanData m) (x : Fin (2 * m) → ℝ)
    (hinside : SamplesInsideAnchors D x) :
    Fin (2 * m) → Fin (3 * m - 1 + 2 * m * (m - 1)) := by
  letI : NeZero (4 * m - 2) := ⟨by have hm := D.hm; omega⟩
  intro r
  refine ⟨fineSampleAnchor D x r + fineSampleEqCount D x r, ?_⟩
  have hle0 : insertPos D.openKnot (x r) + eqCount D.openKnot (x r) ≤ 4 * m - 3 := by
    have hlast : x r < knotAt D.openKnot (4 * m - 3) := by
      rw [knotAt_openKnot_last D]
      exact (hinside r).2
    exact insertPos_add_eqCount_le_pred D.openKnot_mono (x r) hlast
  have hmul : (r : Nat) * (m - 1) ≤ (2 * m - 1) * (m - 1) :=
    Nat.mul_le_mul_right (m - 1) (by omega : (r : Nat) ≤ 2 * m - 1)
  have hmul' : (2 * m - 1) * (m - 1) + (m - 1) = 2 * m * (m - 1) := by
    calc
      (2 * m - 1) * (m - 1) + (m - 1) = ((2 * m - 1) + 1) * (m - 1) := by
        rw [Nat.add_mul]
        simp
      _ = 2 * m * (m - 1) := by
        congr 1
        exact Nat.sub_add_cancel (by have hm := D.hm; omega : 1 ≤ 2 * m)
  unfold fineSampleAnchor fineSampleEqCount
  have hm := D.hm
  have hm1 : 1 ≤ m - 1 := by omega
  have hsum : insertPos D.openKnot (x r) + (r : Nat) * (m - 1) + eqCount D.openKnot (x r) ≤
      4 * m - 3 + (2 * m - 1) * (m - 1) := by
    have hre : insertPos D.openKnot (x r) + (r : Nat) * (m - 1) + eqCount D.openKnot (x r) =
        insertPos D.openKnot (x r) + eqCount D.openKnot (x r) + (r : Nat) * (m - 1) := by
      ac_rfl
    rw [hre]
    exact Nat.add_le_add hle0 hmul
  have hlt : 4 * m - 3 + (2 * m - 1) * (m - 1) < 3 * m - 1 + 2 * m * (m - 1) := by
    rw [← hmul']
    omega
  exact lt_of_le_of_lt hsum hlt
noncomputable def fineCollocation {m : Nat} (D : TwoFanData m) (x : Fin (2 * m) → ℝ) :
    Matrix (Fin (2 * m)) (Fin (3 * m - 1 + 2 * m * (m - 1))) ℝ := by
  letI : NeZero (4 * m - 2 + 2 * m * (m - 1)) := ⟨by have hm := D.hm; omega⟩
  exact fun r j => splineOn (fineKnotVector D x) (j : Nat) (m - 2) (x r)
noncomputable def fineRefineMatrix {m : Nat} (D : TwoFanData m) (x : Fin (2 * m) → ℝ) :
    Matrix (Fin (3 * m - 1 + 2 * m * (m - 1))) (Fin (3 * m - 1)) ℝ := by
  letI : NeZero (4 * m - 2) := ⟨by have hm := D.hm; omega⟩
  exact fun j i => refineList (sampleInsertions x) D.openKnot (m - 2)
    ⟨(i : Nat), by have hm := D.hm; omega⟩ ⟨(j : Nat), by
      have hlen := sampleInsertions_length x
      have hm := D.hm
      omega⟩
end
end ColomboGeneralK2.Odd


