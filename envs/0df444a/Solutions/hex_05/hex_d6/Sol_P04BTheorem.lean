-- Prove2me | solution 1 for P04BTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T00:02:35.932481+00:00
-- url     : https://prove2.me/submissions/b87fd721-a021-4620-a26f-36677c4c623a

import Definitions.hex_68.hex_e1.Def_P04BResult
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace P04BResult

theorem capacity_pos (r q : Nat) : 1 ≤ allocationCapacity r q := by
  induction r with
  | zero => simp [allocationCapacity]
  | succ r ih =>
      have hm : 0 ∈ Finset.range (q + 1) := by simp
      calc
        1 ≤ allocationCapacity r q := ih
        _ = (0 + 1) * allocationCapacity r (q - 0) := by simp
        _ ≤ allocationCapacity (r + 1) q := by
          simpa [allocationCapacity] using
            (Finset.le_sup (s := Finset.range (q + 1))
              (f := fun b => (b + 1) * allocationCapacity r (q - b))
              (b := 0) hm)

theorem finite_oracle_realizes_every_threshold (L : Nat) (t : Fin (L + 1)) :
    ∃ x : Fin L → Bool, ∃ S : Finset (Fin L → Bool),
      x ∉ S ∧ ∀ k : Fin (L + 1), oracleExists S x k ↔ k.val < t.val := by
  classical
  let x : Fin L → Bool := fun _ => false
  by_cases ht : t.val = 0
  · refine ⟨x, ∅, by simp, ?_⟩
    intro k
    simp [oracleExists, ht]
  · have htpos : 1 ≤ t.val := by omega
    let p : Fin L := ⟨t.val - 1, by have := t.isLt; omega⟩
    have hp : p.val + 1 = t.val := by
      simp [p, Nat.sub_add_cancel htpos]
    let y : Fin L → Bool := Function.update x p true
    refine ⟨x, {y}, ?_, ?_⟩
    · intro hx
      have heq : x = y := by simpa using hx
      have hval := congrFun heq p
      simp [x, y, p] at hval
    · intro k
      constructor
      · rintro ⟨z, hz, hagree⟩
        have hzy : z = y := Finset.mem_singleton.mp hz
        subst z
        by_contra hkt
        have hpk : p.val < k.val := by omega
        have hsame := hagree p hpk
        simp [x, y, p] at hsame
      · intro hkt
        refine ⟨y, Finset.mem_singleton_self y, ?_⟩
        intro i hik
        by_cases hip : i = p
        · subst i
          omega
        · simp [x, y, hip]

theorem BudgetVector.values_length {r q : Nat} (v : BudgetVector r q) :
    v.values.length = r := by
  induction v with
  | done => rfl
  | @spend r q b rest ih => simp [BudgetVector.values, ih]

theorem BudgetVector.values_sum_le {r q : Nat} (v : BudgetVector r q) :
    v.values.sum ≤ q := by
  induction v with
  | done => simp [BudgetVector.values]
  | @spend r q b rest ih =>
      have hb : b.val ≤ q := Nat.le_of_lt_succ b.isLt
      simp only [BudgetVector.values, List.sum_cons]
      omega

theorem BudgetVector.product_eq_values_product {r q : Nat}
    (v : BudgetVector r q) :
    v.product = (v.values.map (fun b => b + 1)).prod := by
  induction v with
  | done => rfl
  | @spend r q b rest ih =>
      simp [BudgetVector.product, BudgetVector.values, ih]

def BudgetVector.ofList (q : Nat) :
    (values : List Nat) → values.sum ≤ q → BudgetVector values.length q
  | [], _ => .done
  | b :: values, h =>
      have hb : b ≤ q := by simp [List.sum_cons] at h; omega
      have htail : values.sum ≤ q - b := by
        simp [List.sum_cons] at h
        omega
      .spend ⟨b, Nat.lt_succ_of_le hb⟩ (BudgetVector.ofList (q - b) values htail)

theorem BudgetVector.values_ofList (q : Nat) (values : List Nat)
    (h : values.sum ≤ q) :
    (BudgetVector.ofList q values h).values = values := by
  induction values generalizing q with
  | nil => rfl
  | cons b values ih =>
      have htail : values.sum ≤ q - b := by
        simp [List.sum_cons] at h
        omega
      simp only [BudgetVector.ofList, BudgetVector.values]
      rw [ih (q - b) htail]

theorem BudgetVector.product_le_capacity {r q : Nat}
    (v : BudgetVector r q) : v.product ≤ allocationCapacity r q := by
  induction v with
  | done => simp [BudgetVector.product, allocationCapacity]
  | @spend r q b rest ih =>
      calc
        (b.val + 1) * rest.product
            ≤ (b.val + 1) * allocationCapacity r (q - b.val) :=
              Nat.mul_le_mul_left _ ih
        _ ≤ allocationCapacity (r + 1) q := by
          simpa [allocationCapacity] using
            (Finset.le_sup (s := Finset.range (q + 1))
              (f := fun n => (n + 1) * allocationCapacity r (q - n))
              (b := b.val) (Finset.mem_range.mpr b.isLt))

theorem BudgetVector.exists_product_eq_capacity (r q : Nat) :
    ∃ v : BudgetVector r q, v.product = allocationCapacity r q := by
  induction r generalizing q with
  | zero =>
      exact ⟨.done, by simp [BudgetVector.product, allocationCapacity]⟩
  | succ r ih =>
      let choices := Finset.range (q + 1)
      let value := fun b => (b + 1) * allocationCapacity r (q - b)
      have hne : choices.Nonempty := ⟨0, by simp [choices]⟩
      obtain ⟨b, hb, hsup⟩ := Finset.exists_mem_eq_sup choices hne value
      obtain ⟨rest, hrest⟩ := ih (q - b)
      let first : Fin (q + 1) := ⟨b, Finset.mem_range.mp hb⟩
      refine ⟨.spend first rest, ?_⟩
      change (b + 1) * rest.product = allocationCapacity (r + 1) q
      rw [hrest]
      simpa [allocationCapacity, choices, value] using hsup.symm

theorem fixedSchedule_le_capacity {r q : Nat} (values : List Nat)
    (hlen : values.length = r) (hbudget : values.sum ≤ q) :
    (values.map (fun b => b + 1)).prod ≤ allocationCapacity r q := by
  let v := BudgetVector.ofList q values hbudget
  have hv : v.values = values := BudgetVector.values_ofList q values hbudget
  have hp := BudgetVector.product_eq_values_product v
  rw [← hv, ← hp]
  simpa [v, hlen] using BudgetVector.product_le_capacity v

theorem exists_fixedSchedule_attaining_capacity (r q : Nat) :
    ∃ values : List Nat,
      values.length = r ∧ values.sum ≤ q ∧
      (values.map (fun b => b + 1)).prod = allocationCapacity r q := by
  obtain ⟨v, hv⟩ := BudgetVector.exists_product_eq_capacity r q
  refine ⟨v.values, ?_, BudgetVector.values_sum_le v, ?_⟩
  · exact BudgetVector.values_length v
  · rw [← BudgetVector.product_eq_values_product v, hv]

/-- Transferring one query from a round whose budget exceeds another by at
least two strictly increases the fixed-schedule branch product. -/
theorem balanced_exchange_improves {a b : Nat} (h : b + 2 ≤ a) :
    (a + 1) * (b + 1) < a * (b + 2) := by
  nlinarith

theorem threshold_batch_supports_card_le {L b : Nat}
    (queries : Fin b → Fin (L + 1)) :
    (thresholdBatchSupports queries).card ≤ b + 1 := by
  classical
  let supports := thresholdBatchSupports queries
  let encode : {s // s ∈ supports} → Fin (b + 1) := fun s =>
    ⟨s.val.card, by
      have hsub : s.val ⊆ (Finset.univ : Finset (Fin b)) :=
        Finset.subset_univ _
      have hcard := Finset.card_le_card hsub
      have hcard' : s.val.card ≤ b := by
        simpa only [Finset.card_fin] using hcard
      omega⟩
  have hencode : Function.Injective encode := by
    intro s1 s2 heq
    apply Subtype.ext
    have hcard : s1.val.card = s2.val.card := by
      exact congrArg Fin.val heq
    obtain ⟨t1, ht1, hs1⟩ := Finset.mem_image.mp s1.property
    obtain ⟨t2, ht2, hs2⟩ := Finset.mem_image.mp s2.property
    by_cases h12 : t1.val ≤ t2.val
    · have hsub : thresholdBatchSupport queries t1 ⊆
          thresholdBatchSupport queries t2 := by
        intro i hi
        have hqi := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, lt_of_lt_of_le hqi h12⟩
      have hcard' : (thresholdBatchSupport queries t1).card =
          (thresholdBatchSupport queries t2).card := by
        rw [hs1, hs2]
        exact hcard
      have heq' : thresholdBatchSupport queries t1 =
          thresholdBatchSupport queries t2 :=
        Finset.eq_of_subset_of_card_le hsub hcard'.symm.le
      calc
        s1.val = thresholdBatchSupport queries t1 := hs1.symm
        _ = thresholdBatchSupport queries t2 := heq'
        _ = s2.val := hs2
    · have h21 : t2.val ≤ t1.val := by omega
      have hsub : thresholdBatchSupport queries t2 ⊆
          thresholdBatchSupport queries t1 := by
        intro i hi
        have hqi := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, lt_of_lt_of_le hqi h21⟩
      have hcard' : (thresholdBatchSupport queries t2).card =
          (thresholdBatchSupport queries t1).card := by
        rw [hs2, hs1]
        exact hcard.symm
      have heq' : thresholdBatchSupport queries t2 =
          thresholdBatchSupport queries t1 :=
        Finset.eq_of_subset_of_card_le hsub hcard'.symm.le
      calc
        s1.val = thresholdBatchSupport queries t1 := hs1.symm
        _ = thresholdBatchSupport queries t2 := heq'.symm
        _ = s2.val := hs2
  have hcardle :
      Fintype.card {s // s ∈ supports} ≤ Fintype.card (Fin (b + 1)) :=
    Fintype.card_le_of_injective encode hencode
  rw [Fintype.card_coe] at hcardle
  simpa [supports, Fintype.card_fin] using hcardle


open Finset
private theorem cutoff (L : ℕ) (x : Fin L → Bool) (S : Finset (Fin L → Bool)) (hn : x ∉ S) :
    ∃ t : Fin (L+1), ∀ k, oracleExists S x k ↔ k.val < t.val := by
  classical
  let N := univ.filter (fun k : Fin (L+1) => ¬ oracleExists S x k)
  have ne : N.Nonempty := by
    refine ⟨Fin.last L,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rintro ⟨y,hy,e⟩
    have : x=y := funext fun i => e i i.isLt
    exact hn (this.symm ▸ hy)
  let t := N.min' ne
  have miss := (mem_filter.mp (N.min'_mem ne)).2
  refine ⟨t,fun k => ⟨?_,?_⟩⟩
  · rintro ⟨y,hy,g⟩
    by_contra! h
    exact miss ⟨y,hy,fun i hi => g i (lt_of_lt_of_le hi h)⟩
  · intro h;by_contra nk
    exact (not_le_of_gt h) (N.min'_le k (mem_filter.mpr ⟨mem_univ _,nk⟩))

private theorem upper {L r q : ℕ} {S : Finset (Fin (L+1))} (h : Separates r q S) :
    S.card ≤ allocationCapacity r q := by
  induction h with
  | leaf h => exact h.trans (capacity_pos _ _)
  | @batch r q b S hb cuts _ ih =>
    have eq := sum_fiberwise_of_maps_to (s:=S) (t:=thresholdBatchSupports cuts)
      (g:=thresholdBatchSupport cuts) (fun t _ => mem_image_of_mem _ (mem_univ t)) (fun _ => 1 : Fin (L+1) → ℕ)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at eq
    rw [←eq]
    refine (sum_le_sum ih).trans ?_
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id]
    refine (Nat.mul_le_mul_right _ (threshold_batch_supports_card_le cuts)).trans ?_
    rw [allocationCapacity]
    exact Finset.le_sup (f:=fun j => (j+1)*allocationCapacity r (q-j)) (mem_range.mpr (Nat.lt_succ_of_le hb))

private theorem lower (L r q : ℕ) (S : Finset (Fin (L+1))) (a : ℕ)
    (bounds : ∀ t ∈ S, a ≤ t.val ∧ t.val < a+allocationCapacity r q) : Separates r q S := by
  induction r generalizing q S a with
  | zero =>
    apply Separates.leaf;apply card_le_one.mpr
    intro t ht u hu;apply Fin.ext
    have h := bounds t ht;have g := bounds u hu
    simp only [allocationCapacity] at h g;omega
  | succ r ih =>
    obtain ⟨b,hb,eq⟩ := (range (q+1)).exists_mem_eq_sup ⟨0,by simp⟩
      (fun j => (j+1)*allocationCapacity r (q-j))
    let C := allocationCapacity r (q-b)
    have c : 0<C := capacity_pos _ _
    have ce : allocationCapacity (r+1) q=(b+1)*C := by rw [allocationCapacity];exact eq
    let cuts : Fin b → Fin (L+1) := fun j => ⟨min L (a+(j.val+1)*C-1),by omega⟩
    have responds (j : Fin b) (u : Fin (L+1)) :
        j ∈ thresholdBatchSupport cuts u ↔ a+(j.val+1)*C ≤ u.val := by
      simp [thresholdBatchSupport,cuts]
      have jp : 0 < (j.val+1)*C := Nat.mul_pos (Nat.succ_pos j.val) c
      omega
    refine Separates.batch (Nat.le_of_lt_succ (mem_range.mp hb)) cuts ?_
    intro ans _
    let A := S.filter (fun t => thresholdBatchSupport cuts t = ans)
    rcases A.eq_empty_or_nonempty with e|ne
    · exact Separates.leaf (by change A.card ≤ 1;rw [e];simp)
    obtain ⟨t,ht⟩ := ne
    obtain ⟨mem,ansEq⟩ := mem_filter.mp ht
    obtain ⟨l,u⟩ := bounds t mem
    rw [ce] at u
    let j := (t.val-a)/C
    have bj : j < b+1 := (Nat.div_lt_iff_lt_mul c).mpr (by omega)
    have lo : a+j*C ≤ t.val := by have : j*C ≤ t.val-a := Nat.div_mul_le_self _ _;omega
    have hi : t.val < a+(j+1)*C := by
      have h := Nat.lt_mul_div_succ (t.val-a) c
      rw [mul_comm C] at h;change t.val-a < (j+1)*C at h;omega
    refine ih (q-b) A (a+j*C) ?_
    intro z hz
    obtain ⟨mz,zz⟩ := mem_filter.mp hz
    have same (i : Fin b) : a+(i.val+1)*C ≤ t.val ↔ a+(i.val+1)*C ≤ z.val := by
      rw [←responds i t,←responds i z,ansEq,zz]
    obtain ⟨l',u'⟩ := bounds z mz
    rw [ce] at u'
    constructor
    · by_cases v : j=0
      · simpa [v] using l'
      have h1 : 1≤j := Nat.pos_of_ne_zero v
      have prev : j-1 < b := lt_of_lt_of_le (Nat.sub_lt h1 (by decide : 0<1)) (Nat.le_of_lt_succ bj)
      have p : a+(j-1+1)*C ≤ t.val ↔ a+(j-1+1)*C ≤ z.val := same ⟨j-1,prev⟩
      rw [Nat.sub_add_cancel h1] at p
      exact p.mp lo
    · change z.val<a+j*C+C
      by_cases v : j=b
      · rw [v];rw [Nat.add_mul,one_mul] at u';simpa [add_assoc] using u'
      have p := same ⟨j,by omega⟩
      have z' : z.val < a+(j+1)*C := lt_of_not_ge (fun u => (not_le_of_gt hi) (p.mpr u))
      rw [Nat.add_mul,one_mul] at z';omega

private theorem positiveList (ys : List ℕ) : 0 < (ys.map (fun v => v+1)).prod := by
  induction ys with
  | nil => simp
  | cons a _ ih => exact Nat.mul_pos (Nat.succ_pos a) ih
private theorem balanced (r q : ℕ) : ∃ xs : List ℕ, xs.length = r ∧ xs.sum ≤ q ∧
    (xs.map (fun v => v+1)).prod = allocationCapacity r q ∧ ∀ a ∈ xs, ∀ b ∈ xs, a ≤ b+1 := by
  obtain ⟨xs,hlen,hs,hp⟩ := exists_fixedSchedule_attaining_capacity r q
  refine ⟨xs,hlen,hs,hp,?_⟩
  intro a ha b hb
  by_contra! bad
  have hba : b ∈ xs.erase a := (List.mem_erase_of_ne (by omega : b ≠ a)).mpr hb
  let ys := (xs.erase a).erase b
  have e : xs.Perm (a::b::ys) := (List.perm_cons_erase ha).trans ((List.perm_cons_erase hba).cons a)
  have len : ((a-1)::(b+1)::ys).length = r := e.length_eq.symm.trans hlen
  have sum : ((a-1)::(b+1)::ys).sum ≤ q := by
    rw [e.sum_eq] at hs;simp only [List.sum_cons] at *;omega
  have lim := fixedSchedule_le_capacity _ len sum
  rw [←hp,(e.map (fun v => v+1)).prod_eq] at lim
  simp only [List.map_cons,List.prod_cons,Nat.sub_add_cancel (show 1≤a by omega),← mul_assoc] at lim
  exact (not_lt_of_ge lim) (Nat.mul_lt_mul_of_pos_right (balanced_exchange_improves (by omega)) (positiveList ys))
end P04BResult

theorem solution : P04BResult.Exact := by
  exact ⟨P04BResult.cutoff,P04BResult.finite_oracle_realizes_every_threshold,
    fun _ _ _ _ => P04BResult.upper,P04BResult.lower,
    fun _ _ xs => P04BResult.fixedSchedule_le_capacity xs,P04BResult.balanced⟩
