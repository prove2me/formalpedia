-- Prove2me | solution 1 for ListReplicableBias.LowerBound.discrete_neighborhood_sperner
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:19:57.272909+00:00
-- url     : https://prove2.me/submissions/7ddd3c8d-05f9-4459-a759-596161df5e2a

import Mathlib
import Definitions.hex_a7.hex_69.Def_ListReplicableBias_LowerBound_ListReplicability

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace LRBK

open Finset

lemma card_add_Icc (T : Finset ℤ) (hT : T.Nonempty) (a : ℤ) (m : ℕ) :
    T.card + m ≤ (Finset.image₂ (· + ·) T (Icc a (a + m))).card := by
  classical
  set M := T.max' hT
  have hA : (T.image (· + a)).card = T.card := card_image_of_injective _ (add_left_injective a)
  have hB : (Icc (M + a + 1) (M + a + m)).card = m := by rw [Int.card_Icc]; omega
  have hdisj : Disjoint (T.image (· + a)) (Icc (M + a + 1) (M + a + m)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [mem_image] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have := T.le_max' t ht
    simp only [mem_Icc] at hx'
    omega
  have hsub : T.image (· + a) ∪ Icc (M + a + 1) (M + a + m) ⊆
      Finset.image₂ (· + ·) T (Icc a (a + m)) := by
    intro x hx
    rw [mem_union] at hx
    rw [mem_image₂]
    rcases hx with hx | hx
    · simp only [mem_image] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      exact ⟨t, ht, a, by simp, rfl⟩
    · refine ⟨M, T.max'_mem hT, x - M, ?_, by ring⟩
      simp only [mem_Icc] at hx ⊢; omega
  calc T.card + m = (T.image (· + a) ∪ Icc (M + a + 1) (M + a + m)).card := by
        rw [card_union_of_disjoint hdisj, hA, hB]
    _ ≤ _ := card_le_card hsub

/-- Expansion of a finite set of grid points along coordinate `i` by `{a,…,a+m}`. -/
def expand1 {d : ℕ} (S : Finset (Fin d → ℤ)) (i : Fin d) (a : ℤ) (m : ℕ) :
    Finset (Fin d → ℤ) :=
  (S ×ˢ Icc a (a + m)).image (fun p => Function.update p.1 i (p.1 i + p.2))

lemma expand1_card {d : ℕ} (S : Finset (Fin d → ℤ)) (i : Fin d) (a : ℤ) (m : ℕ)
    (R : Finset ℤ) (L : ℕ) (hR : R.card ≤ L) (hS : ∀ y ∈ S, y i ∈ R) :
    S.card * (L + m) ≤ (expand1 S i a m).card * L := by
  classical
  set π : (Fin d → ℤ) → (Fin d → ℤ) := fun y => Function.update y i 0 with hπ
  rw [card_eq_sum_card_fiberwise (f := π) (t := S.image π) (fun y hy => mem_image_of_mem π hy)]
  rw [card_eq_sum_card_fiberwise (f := π) (s := expand1 S i a m) (t := S.image π) ?_]
  · rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro w hw
    have hwi : w i = 0 := by
      obtain ⟨y, _, rfl⟩ := mem_image.1 hw
      simp [π]
    set F := S.filter (fun y => π y = w) with hF
    set T := F.image (fun y => y i) with hT
    have hFT : T.card = F.card := by
      apply card_image_of_injOn
      intro y hy y' hy' h
      simp only [F, coe_filter, Set.mem_ofPred_eq] at hy hy'
      funext j
      by_cases hj : j = i
      · subst hj; exact h
      · have := congrFun (hy.2.trans hy'.2.symm) j
        simpa [π, Function.update_of_ne hj] using this
    have hTR : T ⊆ R := by
      intro t ht
      simp only [T, mem_image] at ht
      obtain ⟨y, hy, rfl⟩ := ht
      exact hS y (mem_filter.1 hy).1
    have hTne : T.Nonempty := by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hw
      exact ⟨y i, mem_image_of_mem _ (mem_filter.2 ⟨hy, rfl⟩)⟩
    have h1 := card_add_Icc T hTne a m
    have h2 : (Finset.image₂ (· + ·) T (Icc a (a + m))).card ≤
        ((expand1 S i a m).filter (fun y => π y = w)).card := by
      apply card_le_card_of_injOn (fun t => Function.update w i t)
      · intro t ht
        rw [mem_coe, mem_image₂] at ht
        obtain ⟨u, hu, e, he, rfl⟩ := ht
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hu
        have hyF := mem_filter.1 hy
        rw [mem_coe, mem_filter]
        refine ⟨?_, ?_⟩
        · simp only [expand1, mem_image, mem_product]
          refine ⟨(y, e), ⟨hyF.1, he⟩, ?_⟩
          rw [← hyF.2]
          simp [π]
        · simp only [π, Function.update_idem]
          rw [Function.update_eq_self_iff]
          exact hwi.symm
      · intro t _ t' _ h
        have := congrFun h i
        simpa using this
    have h3 : T.card ≤ L := (card_le_card hTR).trans hR
    rw [← hFT]
    nlinarith
  · intro z hz
    simp only [expand1, coe_image, Set.mem_image, coe_product, Set.mem_prod, mem_coe] at hz
    obtain ⟨⟨y, e⟩, ⟨hy, he⟩, rfl⟩ := hz
    rw [mem_coe]
    refine mem_image.2 ⟨y, hy, ?_⟩
    simp [π]


open Classical in
/-- Partial expansion of `Y` in the coordinates of `s`. -/
def Ex {d : ℕ} (E Y : Finset (Fin d → ℤ)) (a : Fin d → ℤ) (m : ℕ) (s : Finset (Fin d)) :
    Finset (Fin d → ℤ) :=
  E.filter (fun z => ∃ y ∈ Y, ∀ j, z j - y j ∈ (if j ∈ s then Icc (a j) (a j + m) else {0}))

lemma Ex_count {d : ℕ} (E Y : Finset (Fin d → ℤ)) (a : Fin d → ℤ) (m : ℕ)
    (B : Finset ℤ) (hE : ∀ z, z ∈ E ↔ ∀ j, z j ∈ B) (hYE : Y ⊆ E)
    (R : Fin d → Finset ℤ) (L : ℕ) (hR : ∀ j, (R j).card ≤ L)
    (hYR : ∀ y ∈ Y, ∀ j, y j ∈ R j)
    (hsh : ∀ y ∈ Y, ∀ j, ∀ e ∈ Icc (a j) (a j + m), y j + e ∈ B) (s : Finset (Fin d)) :
    Y.card * (L + m) ^ s.card ≤ (Ex E Y a m s).card * L ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [card_empty, pow_zero, mul_one]
    apply card_le_card
    intro y hy
    simp only [Ex, mem_filter]
    exact ⟨hYE hy, y, hy, fun j => by simp⟩
  | insert i s hi ih =>
    rw [card_insert_of_notMem hi]
    have hsub : expand1 (Ex E Y a m s) i (a i) m ⊆ Ex E Y a m (insert i s) := by
      intro z hz
      simp only [expand1, mem_image, mem_product] at hz
      obtain ⟨⟨z', e⟩, ⟨hz', he⟩, rfl⟩ := hz
      simp only [Ex, mem_filter] at hz' ⊢
      obtain ⟨hz'E, y, hy, hoff⟩ := hz'
      have hzi : z' i = y i := by
        have := hoff i
        rw [if_neg hi, mem_singleton] at this
        omega
      refine ⟨?_, y, hy, ?_⟩
      · rw [hE] at hz'E ⊢
        intro j
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self]
          rw [hzi]
          exact hsh y hy j e he
        · rw [Function.update_of_ne hj]
          exact hz'E j
      · intro j
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, mem_insert_self, if_true]
          rw [hzi]
          simpa using he
        · rw [Function.update_of_ne hj]
          have := hoff j
          by_cases hjs : j ∈ s
          · rw [if_pos hjs] at this
            rw [if_pos (mem_insert_of_mem hjs)]
            exact this
          · rw [if_neg hjs] at this
            rw [if_neg (by simp [hj, hjs])]
            exact this
    have hcnt := expand1_card (Ex E Y a m s) i (a i) m (R i) L (hR i) (by
      intro z hz
      simp only [Ex, mem_filter] at hz
      obtain ⟨_, y, hy, hoff⟩ := hz
      have := hoff i
      rw [if_neg hi, mem_singleton] at this
      have hzi : z i = y i := by omega
      rw [hzi]
      exact hYR y hy i)
    have h3 := card_le_card hsub
    calc Y.card * (L + m) ^ (s.card + 1)
        = (Y.card * (L + m) ^ s.card) * (L + m) := by ring
      _ ≤ ((Ex E Y a m s).card * L ^ s.card) * (L + m) := Nat.mul_le_mul_right _ ih
      _ = ((Ex E Y a m s).card * (L + m)) * L ^ s.card := by ring
      _ ≤ ((expand1 (Ex E Y a m s) i (a i) m).card * L) * L ^ s.card :=
          Nat.mul_le_mul_right _ hcnt
      _ ≤ ((Ex E Y a m (insert i s)).card * L) * L ^ s.card :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)
      _ = (Ex E Y a m (insert i s)).card * L ^ (s.card + 1) := by ring


theorem main_disc {d : ℕ} {C : Type*} (n m : ℕ)
    (χ : (Fin d → ℤ) → C)
    (hχ : ∀ x y : Fin d → ℤ, (∀ i, 0 ≤ x i ∧ x i ≤ n) → (∀ i, 0 ≤ y i ∧ y i ≤ n) →
      ∀ i, x i = 0 → y i = n → χ x ≠ χ y) :
    ∃ P : Fin d → ℤ, (∀ i, 0 ≤ P i ∧ P i ≤ n) ∧ ∃ T : Finset (Fin d → ℤ),
      (∀ y ∈ T, ∀ i, 0 ≤ y i ∧ y i ≤ n ∧ |y i - P i| ≤ m) ∧
      Set.InjOn χ (T : Set (Fin d → ℤ)) ∧
      ((n : ℝ) + 2 * m) ^ d ≤ (T.card : ℝ) * ((n : ℝ) + m) ^ d := by
  classical
  let cl : (Fin d → ℤ) → (Fin d → ℤ) := fun y j => max 0 (min (y j) (n : ℤ))
  have hcl_mem : ∀ y : Fin d → ℤ, ∀ j, 0 ≤ cl y j ∧ cl y j ≤ n := by
    intro y j; simp only [cl]; omega
  let B : Finset ℤ := Icc (-(m : ℤ)) (n + m)
  let E : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ => B)
  have hE : ∀ z, z ∈ E ↔ ∀ j, z j ∈ B := fun z => Fintype.mem_piFinset
  let γ : (Fin d → ℤ) → C := fun y => χ (cl y)
  let Cs : Finset C := E.image γ
  let Y : C → Finset (Fin d → ℤ) := fun c => E.filter (fun y => γ y = c)
  let o : C → Fin d → Prop := fun c j => ∀ y ∈ Y c, 1 ≤ y j
  have ho : ∀ c j, ¬ o c j → ∀ y ∈ Y c, y j ≤ n - 1 := by
    intro c j hno y hy
    by_contra hlt
    simp only [o, not_forall] at hno
    obtain ⟨y', hy', h'⟩ := hno
    have hy1 := (mem_filter.1 hy).2
    have hy'1 := (mem_filter.1 hy').2
    apply hχ (cl y') (cl y) (hcl_mem y') (hcl_mem y) j _ _ (hy'1.trans hy1.symm)
    · simp only [cl]; omega
    · simp only [cl]; omega
  let a : C → Fin d → ℤ := fun c j => if o c j then -(m : ℤ) else 0
  let R : C → Fin d → Finset ℤ := fun c j =>
    if o c j then Icc 1 ((n : ℤ) + m) else Icc (-(m : ℤ)) ((n : ℤ) - 1)
  let Z : C → Finset (Fin d → ℤ) := fun c => Ex E (Y c) (a c) m univ
  have hZ : ∀ c, (Y c).card * (n + m + m) ^ d ≤ (Z c).card * (n + m) ^ d := by
    intro c
    have := Ex_count E (Y c) (a c) m B hE (filter_subset _ _) (R c) (n + m)
      (by
        intro j
        simp only [R]
        split_ifs <;> rw [Int.card_Icc] <;> omega)
      (by
        intro y hy j
        have hyE := (hE y).1 (mem_filter.1 hy).1 j
        simp only [B, mem_Icc] at hyE
        simp only [R]
        split_ifs with h
        · rw [mem_Icc]; exact ⟨h y hy, hyE.2⟩
        · rw [mem_Icc]; exact ⟨hyE.1, ho c j h y hy⟩)
      (by
        intro y hy j e he
        have hyE := (hE y).1 (mem_filter.1 hy).1 j
        simp only [B, mem_Icc] at hyE ⊢
        simp only [a] at he
        split_ifs at he with h
        · have := h y hy; rw [mem_Icc] at he; omega
        · have := ho c j h y hy; rw [mem_Icc] at he; omega)
      univ
    simpa [card_univ, Fintype.card_fin] using this
  have hsumY : ∑ c ∈ Cs, (Y c).card = E.card := (card_eq_sum_card_image γ E).symm
  let cnt : (Fin d → ℤ) → ℕ := fun P => (Cs.filter (fun c => P ∈ Z c)).card
  have hsumZ : ∑ c ∈ Cs, (Z c).card = ∑ P ∈ E, cnt P := by
    have h1 : ∀ c, (Z c).card = (E.filter (· ∈ Z c)).card := by
      intro c; congr 1; ext P
      simp only [mem_filter, iff_and_self]
      intro hP; exact (mem_filter.1 hP).1
    rw [sum_congr rfl (fun c _ => h1 c)]
    simp only [cnt, card_filter]
    rw [sum_comm]
  have hE_ne : E.Nonempty := ⟨0, by rw [hE]; intro j; simp [B]; omega⟩
  have hex : ∃ P ∈ E, (n + m + m) ^ d ≤ cnt P * (n + m) ^ d := by
    by_contra h
    simp only [not_exists, not_and, not_le] at h
    have h1 : ∑ P ∈ E, cnt P * (n + m) ^ d < ∑ P ∈ E, (n + m + m) ^ d :=
      sum_lt_sum_of_nonempty hE_ne h
    have h2 : E.card * (n + m + m) ^ d ≤ ∑ c ∈ Cs, (Z c).card * (n + m) ^ d := by
      rw [← hsumY, sum_mul]; exact sum_le_sum (fun c _ => hZ c)
    rw [← sum_mul, hsumZ] at h2
    rw [← sum_mul, sum_const, smul_eq_mul] at h1
    exact absurd (lt_of_le_of_lt h2 h1) (lt_irrefl _)
  obtain ⟨P, hPE, hP⟩ := hex
  let Sel := Cs.filter (fun c => P ∈ Z c)
  have hsel : ∀ c ∈ Sel, ∃ y ∈ Y c, ∀ j, P j - y j ∈ Icc (a c j) (a c j + m) := by
    intro c hc
    have := (mem_filter.1 hc).2
    simp only [Z, Ex, mem_filter, mem_univ, if_true] at this
    exact this.2
  choose! yc hyc using hsel
  have hχy : ∀ c ∈ Sel, χ (cl (yc c)) = c := fun c hc => (mem_filter.1 (hyc c hc).1).2
  let T := Sel.image (fun c => cl (yc c))
  have hPB := (hE P).1 hPE
  refine ⟨cl P, hcl_mem P, T, ?_, ?_, ?_⟩
  · intro x hx j
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
    refine ⟨(hcl_mem _ j).1, (hcl_mem _ j).2, ?_⟩
    have h := (hyc c hc).2 j
    have hac : a c j = -(m : ℤ) ∨ a c j = 0 := by
      simp only [a]; split_ifs <;> simp
    rw [mem_Icc] at h
    rw [abs_le]; simp only [cl]; constructor <;> omega
  · intro x hx x' hx' h
    rw [mem_coe] at hx hx'
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
    obtain ⟨c', hc', rfl⟩ := mem_image.1 hx'
    rw [hχy c hc, hχy c' hc'] at h
    subst h; rfl
  · have hcard : T.card = Sel.card := by
      apply card_image_of_injOn
      intro c hc c' hc' h
      have := congrArg χ h
      rwa [hχy c hc, hχy c' hc'] at this
    rw [hcard]
    have h' : ((n + m + m : ℕ) : ℝ) ^ d ≤ (Sel.card : ℝ) * ((n + m : ℕ) : ℝ) ^ d := by
      exact_mod_cast hP
    push_cast at h'
    convert h' using 2
    ring

end LRBK

theorem solution {d : ℕ} {C : Type*} (n m : ℕ)
    (χ : (Fin d → ℤ) → C)
    (hχ : ∀ x y : Fin d → ℤ, (∀ i, 0 ≤ x i ∧ x i ≤ n) → (∀ i, 0 ≤ y i ∧ y i ≤ n) →
      ∀ i, x i = 0 → y i = n → χ x ≠ χ y) :
    ∃ P : Fin d → ℤ, (∀ i, 0 ≤ P i ∧ P i ≤ n) ∧ ∃ T : Finset (Fin d → ℤ),
      (∀ y ∈ T, ∀ i, 0 ≤ y i ∧ y i ≤ n ∧ |y i - P i| ≤ m) ∧
      Set.InjOn χ (T : Set (Fin d → ℤ)) ∧
      ((n : ℝ) + 2 * m) ^ d ≤ (T.card : ℝ) * ((n : ℝ) + m) ^ d :=
  LRBK.main_disc n m χ hχ
