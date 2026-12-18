-- Prove2me | solution 1 for AutobidShopping.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:37:10.447186+00:00
-- url     : https://prove2.me/submissions/ef623f8e-9750-4343-b2c6-c8611eb27874

import Theorems.hex_96.hex_c8.Thm_AutobidShopping_claim_4
import Mathlib
import Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model
import Definitions.hex_b8.hex_47.Def_AutobidShopping_Payments
import Definitions.hex_b3.hex_f3.Def_AutobidShopping_PoASets

open AutobidShopping Filter Topology
private theorem layer {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (a : Alloc n m) :
    welfare v c a = ∑ k : Fin K, (c k - ctr c (k+1)) *
      ∑ x ∈ topSet a (k+1), v x := by
  classical
  have coeff (t : ℕ) : (∑ k : Fin K, if t ≤ k.val then c k - ctr c (k+1) else 0) = ctr c t := by
    let f := fun j => ctr c (max t j)
    have step (k : Fin K) : (if t ≤ k.val then c k - ctr c (k+1) else 0) =
        f k - f (k+1) := by
      by_cases h : t ≤ k.val
      · simp only [if_pos h, f, max_eq_right h, max_eq_right (by omega : t ≤ k.val+1)]
        simp [ctr]
      · simp [f, h, max_eq_left (by omega : k.val ≤ t), max_eq_left (by omega : k.val+1 ≤ t)]
    simp_rw [step]
    rw [Fin.sum_univ_eq_sum_range (fun j => f j - f (j+1)), Finset.sum_range_sub']
    simp only [f, max_eq_left (Nat.zero_le t)]
    rw [show ctr c (max t K) = 0 by simp [ctr]]
    simp
  unfold welfare bidderValue
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [topSet, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  rw [← Equiv.sum_comp a]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Equiv.symm_apply_apply, Nat.lt_succ_iff]
  rw [← coeff t]
  simp only [Finset.sum_mul, ite_mul, zero_mul]

private theorem flat {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (a : Alloc n m) :
    welfare v c a = ∑ t : Fin (n*m), ctr c t * v (a t) := by
  unfold welfare bidderValue
  rw [Finset.sum_comm]
  simp

private theorem decreasing {K : ℕ} {c : Fin K → ℝ} (hc : Antitone c) (hn : ∀ i, 0 ≤ c i) :
    Antitone (ctr c) := by
  intro s t h
  unfold ctr
  split <;> split
  · exact hc h
  · omega
  · apply hn
  · rfl

private theorem optimal {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ)
    (hI : IsInstance v c) (o : Alloc n m) (ho : IsValid v o) : welfare v c o = optWelfare v c := by
  apply le_antisymm (Finset.le_sup' _ (Finset.mem_univ o))
  apply Finset.sup'_le
  intro a _
  have hc : Antitone (fun t : Fin (n*m) => ctr c t) :=
    fun _ _ h => decreasing hI.2.2.1 (fun i => (hI.2.2.2 i).1) h
  have hv : Antitone (fun t => v (o t)) := fun _ _ h => ho _ _ h
  simpa [flat] using (hc.monovary hv).sum_mul_comp_perm_le_sum_mul (σ := a.trans o.symm)

theorem solution {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (hI : IsInstance v c)
    (α : Fin n → ℝ) (hα : ∀ i, 1 ≤ α i) (a : Alloc n m)
    (ha : IsValid (uniformBids α v) a) :
    ∃ aopt : Alloc n m, welfare v c aopt = optWelfare v c ∧
      ∑ k : Fin K, (c k - ctr c ((k : ℕ) + 1)) *
          ∑ x ∈ topSet aopt ((k : ℕ) + 1) \ topSet a ((k : ℕ) + 1), v x ≤
        revenue Mechanism.GSP c (uniformBids α v) a := by
  classical
  let o := optAlloc v a
  have ho : IsValid v o := fun _ _ h => Tuple.monotone_sort (fun t => OrderDual.toDual (v (a t))) h
  refine ⟨o,optimal v c hI o ho,?_⟩
  let b := uniformBids α v
  let p := fun x => gspPrice b a (a.symm x)
  have hp (x) : 0 ≤ p x := by
    dsimp [p,gspPrice]
    split
    next h =>
      obtain ⟨s,hs⟩ := h
      exact (mul_nonneg ((zero_le_one.trans (hα _))) (hI.1 _)).trans (Finset.le_sup' (fun t => b (a t)) hs)
    · rfl
  have heq : revenue Mechanism.GSP c b a = welfare p c a := by
    simp [revenue, payment,gspPayment,welfare,bidderValue,p]
  change _ ≤ revenue Mechanism.GSP c b a
  rw [heq,layer]
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (by
    have h := decreasing hI.2.2.1 (fun i => (hI.2.2.2 i).1) (Nat.le_succ k.val)
    simpa [ctr] using h))
  let S := topSet a (k+1)
  let T := topSet o (k+1)
  have card (d : Alloc n m) : (topSet d (k+1)).card =
      (Finset.univ.filter fun t : Fin (n*m) => t.val < k.val+1).card := by
    apply Finset.card_bij' (fun x _ => d.symm x) (fun t _ => d t)
    all_goals simp [topSet]
  have hcard : (T \ S).card = (S \ T).card := by
    have h := Finset.card_sdiff_add_card_inter T S
    have h' := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm S T] at h'
    have hst : S.card = T.card := (card a).trans (card o).symm
    omega
  let e : ↥(T \ S) ≃ ↥(S \ T) := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hcard)
  calc
    ∑ y ∈ T \ S, v y = ∑ y : ↥(T \ S), v y := (Finset.sum_coe_sort ..).symm
    _ ≤ ∑ y : ↥(T \ S), p (e y) := by
      apply Finset.sum_le_sum
      intro y _
      let x := e y
      have hne := claim_4 v c hI α (fun i => lt_of_lt_of_le zero_lt_one (hα i))
        a ha (k+1) x x.property y y.property
      have hx := (Finset.mem_sdiff.mp x.property).1
      have hy := (Finset.mem_sdiff.mp y.property).2
      change x.val ∈ topSet a _ at hx
      change y.val ∉ topSet a _ at hy
      simp only [topSet,Finset.mem_filter,Finset.mem_univ,true_and,not_lt] at hx hy
      have hr : a.symm x.val < a.symm y.val := Fin.mk_lt_mk.mpr (lt_of_lt_of_le hx hy)
      have hm : a.symm y.val ∈ Finset.univ.filter (fun s => a.symm x.val < s ∧
          (a s).1 ≠ (a (a.symm x.val)).1) := by simp [hr,Ne.symm hne]
      change v y.val ≤ gspPrice b a (a.symm x.val)
      rw [gspPrice,dif_pos ⟨_,hm⟩]
      apply le_trans _ (Finset.le_sup' _ hm)
      simp only [Equiv.apply_symm_apply]
      exact le_mul_of_one_le_left (hI.1 _) (hα _)
    _ = ∑ x ∈ S \ T, p x := (e.sum_comp (fun x => p x.val)).trans (Finset.sum_coe_sort ..)
    _ ≤ ∑ x ∈ S, p x := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => hp x)
