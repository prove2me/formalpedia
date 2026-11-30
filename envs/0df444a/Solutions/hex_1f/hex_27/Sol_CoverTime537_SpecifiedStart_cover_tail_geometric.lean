-- Prove2me | solution 1 for CoverTime537.SpecifiedStart.cover_tail_geometric
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:22:18.502752+00:00
-- url     : https://prove2.me/submissions/fe638657-2641-4422-92da-8f56e6c00787

import Definitions.hex_8c.hex_8c.Def_CoverTime537_SpecifiedStart_Walk

set_option linter.unusedSectionVars false
namespace CoverTime537.SpecifiedStart.Walk
open MarkovMixing
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

theorem sum_cons_split {n : ℕ} (f : (Fin (n+2) → V) → ℝ) :
    ∑ ω, f ω = ∑ a, ∑ ω' : Fin (n+1) → V, f (Fin.cons a ω') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => V)) _ _ (fun _ => rfl)).symm

theorem sum_fin_one (f : (Fin 1 → V) → ℝ) :
    ∑ ω, f ω = ∑ a, f (fun _ => a) := by
  exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) V) _ _ (fun ω => by
    congr 1; funext i; rw [Subsingleton.elim i default]; rfl))

theorem pathWeight_cons (P : Matrix V V ℝ) {n : ℕ} (a : V) (ω' : Fin (n+1) → V) :
    pathWeight P (Fin.cons a ω' : Fin (n+2) → V) = P a (ω' 0) * pathWeight P ω' := by
  simp only [pathWeight, Fin.prod_univ_succ]
  congr 1

theorem pathWeight_zero (P : Matrix V V ℝ) (ω : Fin 1 → V) : pathWeight P ω = 1 := by
  simp [pathWeight]

theorem forall_cons_ne {n : ℕ} (a y : V) (ω' : Fin (n+1) → V) :
    (∀ i : Fin (n+2), (Fin.cons a ω' : Fin (n+2) → V) i ≠ y) ↔ a ≠ y ∧ ∀ i, ω' i ≠ y := by
  constructor
  · intro h; exact ⟨by simpa using h 0, fun i => by simpa using h i.succ⟩
  · intro h i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h.1
    · simpa using h.2 j

noncomputable def gCov (P : Matrix V V ℝ) : ℕ → Finset V → V → ℝ
  | 0, S, x => if insert x S = Finset.univ then 0 else 1
  | t+1, S, x => ∑ y, P x y * gCov P t (insert x S) y

theorem cyl_eq (P : Matrix V V ℝ) : ∀ (t : ℕ) (S : Finset V) (x : V),
    (∑ ω : Fin (t+1) → V,
      if ω 0 = x ∧ ∃ y, y ∉ S ∧ ∀ i, ω i ≠ y then pathWeight P ω else 0) = gCov P t S x
  | 0, S, x => by
    rw [sum_fin_one]
    simp only [pathWeight_zero, gCov]
    simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases h : insert x S = Finset.univ
    · rw [if_pos h, if_neg]
      rintro ⟨y, hy, hxy⟩
      have : y ∈ insert x S := h ▸ Finset.mem_univ y
      rcases Finset.mem_insert.1 this with h1 | h1
      · exact hxy 0 h1.symm
      · exact hy h1
    · rw [if_neg h, if_pos]
      obtain ⟨y, hy⟩ : ∃ y, y ∉ insert x S := by
        by_contra hc; push Not at hc; exact h (Finset.eq_univ_iff_forall.2 hc)
      rw [Finset.mem_insert, not_or] at hy
      exact ⟨y, hy.2, fun _ => Ne.symm hy.1⟩
  | t+1, S, x => by
    rw [sum_cons_split]
    simp only [gCov, Fin.cons_zero, forall_cons_ne, pathWeight_cons]
    simp_rw [← cyl_eq P t (insert x S)]
    have hL : ∀ a : V, (∑ ω' : Fin (t+1) → V,
        if a = x ∧ ∃ y, y ∉ S ∧ a ≠ y ∧ ∀ i, ω' i ≠ y then P a (ω' 0) * pathWeight P ω' else 0) =
        if a = x then ∑ ω' : Fin (t+1) → V,
          (if ∃ y, y ∉ insert x S ∧ ∀ i, ω' i ≠ y then P x (ω' 0) * pathWeight P ω' else 0) else 0 := by
      intro a
      by_cases ha : a = x
      · subst ha; rw [if_pos rfl]
        refine Finset.sum_congr rfl (fun ω' _ => ?_)
        congr 1
        apply propext
        constructor
        · rintro ⟨-, y, hy, hxy, hy2⟩
          exact ⟨y, by rw [Finset.mem_insert, not_or]; exact ⟨Ne.symm hxy, hy⟩, hy2⟩
        · rintro ⟨y, hy, hy2⟩
          rw [Finset.mem_insert, not_or] at hy
          exact ⟨rfl, y, hy.2, Ne.symm hy.1, hy2⟩
      · rw [if_neg ha]
        exact Finset.sum_eq_zero (fun ω' _ => by rw [if_neg (fun h => ha h.1)])
    rw [Finset.sum_congr rfl (fun a _ => hL a), Finset.sum_ite_eq' Finset.univ x, if_pos (Finset.mem_univ x)]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ω' _ => ?_)
    rw [Finset.sum_eq_single (ω' 0)]
    · by_cases h : ∃ y, y ∉ insert x S ∧ ∀ i, ω' i ≠ y
      · rw [if_pos h, if_pos ⟨rfl, h⟩]
      · rw [if_neg h, if_neg (fun h' => h h'.2), mul_zero]
    · intro b _ hb
      rw [if_neg (fun h => hb h.1.symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem coverTail_eq_gCov (P : Matrix V V ℝ) (x : V) (t : ℕ) :
    coverTailProb P x t = gCov P t ∅ x := by
  rw [← cyl_eq]; unfold coverTailProb
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  simp only [Finset.notMem_empty, not_false_eq_true, true_and]

section stoch
variable {P : Matrix V V ℝ} (hP : IsStochastic P)
include hP

theorem entry_le_one (x y : V) : P x y ≤ 1 := by
  rw [← hP.2 x]
  exact Finset.single_le_sum (fun z _ => hP.1 x z) (Finset.mem_univ y)

theorem pathWeight_nonneg' {n : ℕ} (ω : Fin (n+1) → V) : 0 ≤ pathWeight P ω :=
  Finset.prod_nonneg (fun i _ => hP.1 _ _)

theorem pathWeight_le_one' {n : ℕ} (ω : Fin (n+1) → V) : pathWeight P ω ≤ 1 :=
  Finset.prod_le_one (fun i _ => hP.1 _ _) (fun i _ => entry_le_one hP _ _)

theorem gCov_nonneg : ∀ t S x, 0 ≤ gCov P t S x
  | 0, S, x => by simp only [gCov]; split_ifs <;> norm_num
  | t+1, S, x => Finset.sum_nonneg (fun y _ => mul_nonneg (hP.1 x y) (gCov_nonneg t _ y))

theorem gCov_le_one : ∀ t S x, gCov P t S x ≤ 1
  | 0, S, x => by simp only [gCov]; split_ifs <;> norm_num
  | t+1, S, x => by
    simp only [gCov]
    calc ∑ y, P x y * gCov P t (insert x S) y ≤ ∑ y, P x y * 1 :=
          Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (gCov_le_one t _ y) (hP.1 x y))
      _ = 1 := by simp [hP.2 x]

theorem gCov_eq_zero_of_univ : ∀ t S x, insert x S = Finset.univ → gCov P t S x = 0
  | 0, S, x, h => by simp [gCov, h]
  | t+1, S, x, h => by
    simp only [gCov]
    refine Finset.sum_eq_zero (fun y _ => ?_)
    have hh : insert y (insert x S) = Finset.univ := by
      rw [h]; exact Finset.eq_univ_iff_forall.2 (fun z => Finset.mem_insert_of_mem (Finset.mem_univ z))
    rw [gCov_eq_zero_of_univ t _ y hh, mul_zero]

theorem gCov_succ_le : ∀ t S x, gCov P (t+1) S x ≤ gCov P t S x
  | 0, S, x => by
    by_cases h : insert x S = Finset.univ
    · rw [gCov_eq_zero_of_univ hP 1 S x h, gCov_eq_zero_of_univ hP 0 S x h]
    · have : gCov P 0 S x = 1 := by simp [gCov, h]
      rw [this]; exact gCov_le_one hP 1 S x
  | t+1, S, x => by
    simp only [gCov] at *
    exact Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
      (gCov_succ_le t _ y) (hP.1 x y))

theorem gCov_anti {s t : ℕ} (h : s ≤ t) (S : Finset V) (x : V) :
    gCov P t S x ≤ gCov P s S x := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (gCov_succ_le hP _ S x).trans ih

theorem gCov_path_bound (s : ℕ) (B : ℝ) (hB : ∀ S' y, gCov P s S' y ≤ B) (hB0 : 0 ≤ B) :
    ∀ (ℓ : ℕ) (ω : Fin (ℓ+1) → V) (S : Finset V),
      gCov P (s + ℓ) S (ω 0) ≤
        B - (if ∀ y, y ∈ S ∨ ∃ i, ω i = y then pathWeight P ω else 0) * B
  | 0, ω, S => by
    by_cases h : ∀ y, y ∈ S ∨ ∃ i, ω i = y
    · rw [if_pos h, pathWeight_zero, one_mul, sub_self]
      apply le_of_eq
      apply gCov_eq_zero_of_univ hP
      refine Finset.eq_univ_iff_forall.2 (fun y => ?_)
      rcases h y with h1 | ⟨i, hi⟩
      · exact Finset.mem_insert_of_mem h1
      · rw [show i = 0 from Fin.fin_one_eq_zero i] at hi; rw [hi]; exact Finset.mem_insert_self _ _
    · rw [if_neg h, zero_mul, sub_zero]; exact hB S _
  | ℓ+1, ω, S => by
    obtain ⟨a, ω', rfl⟩ : ∃ a ω', ω = (Fin.cons a ω' : Fin (ℓ+2) → V) :=
      ⟨ω 0, Fin.tail ω, (Fin.cons_self_tail ω).symm⟩
    have ih := gCov_path_bound s B hB hB0 ℓ ω' (insert a S)
    have hcond : (∀ y, y ∈ S ∨ ∃ i, (Fin.cons a ω' : Fin (ℓ+2) → V) i = y) ↔
        (∀ y, y ∈ insert a S ∨ ∃ i, ω' i = y) := by
      constructor
      · intro h y
        rcases h y with h1 | ⟨i, hi⟩
        · exact Or.inl (Finset.mem_insert_of_mem h1)
        · revert hi
          refine Fin.cases (fun hi => ?_) (fun j hj => ?_) i
          · left; simp at hi; rw [← hi]; exact Finset.mem_insert_self _ _
          · right; exact ⟨j, by simpa using hj⟩
      · intro h y
        rcases h y with h1 | ⟨i, hi⟩
        · rcases Finset.mem_insert.1 h1 with h2 | h2
          · right; exact ⟨0, by simp [h2]⟩
          · left; exact h2
        · right; exact ⟨i.succ, by simpa using hi⟩
    rw [Fin.cons_zero, show s + (ℓ+1) = (s+ℓ) + 1 by ring]
    simp only [gCov]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (ω' 0))]
    have hrest : ∑ y ∈ Finset.univ.erase (ω' 0), P a y * gCov P (s+ℓ) (insert a S) y ≤
        ∑ y ∈ Finset.univ.erase (ω' 0), P a y * B :=
      Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
        ((gCov_anti hP (Nat.le_add_right s ℓ) _ y).trans (hB _ y)) (hP.1 a y))
    have hsum : P a (ω' 0) * B + ∑ y ∈ Finset.univ.erase (ω' 0), P a y * B = B := by
      rw [Finset.add_sum_erase _ (fun y => P a y * B) (Finset.mem_univ (ω' 0)),
        ← Finset.sum_mul, hP.2 a, one_mul]
    have h1 := mul_le_mul_of_nonneg_left ih (hP.1 a (ω' 0))
    rw [pathWeight_cons]
    by_cases hc : ∀ y, y ∈ insert a S ∨ ∃ i, ω' i = y
    · rw [if_pos hc] at h1; rw [if_pos (hcond.2 hc)]; nlinarith
    · rw [if_neg hc] at h1; rw [if_neg (fun h => hc (hcond.1 h))]; nlinarith

theorem gCov_geom (L : ℕ) (q : ℝ)
    (hcov : ∀ x, ∃ ℓ ≤ L, ∃ ω : Fin (ℓ+1) → V, ω 0 = x ∧ (∀ y, ∃ i, ω i = y) ∧
      q ≤ pathWeight P ω) (hq : 0 < q) :
    ∀ k S x, gCov P (k * (L+1)) S x ≤ (1 - q) ^ k := by
  intro k
  induction k with
  | zero => intro S x; simpa using gCov_le_one hP 0 S x
  | succ k ih =>
    intro S x
    obtain ⟨ℓ, hℓ, ω, h0, hc, hw⟩ := hcov x
    have hq1 : q ≤ 1 := hw.trans (pathWeight_le_one' hP ω)
    have hB0 : (0:ℝ) ≤ (1 - q) ^ k := pow_nonneg (by linarith) k
    have := gCov_path_bound hP (k * (L+1)) _ ih hB0 ℓ ω S
    rw [if_pos (fun y => Or.inr (hc y)), h0] at this
    calc gCov P ((k+1) * (L+1)) S x ≤ gCov P (k * (L+1) + ℓ) S x :=
          gCov_anti hP (by nlinarith) S x
      _ ≤ _ := this
      _ ≤ (1 - q) ^ k - q * (1 - q) ^ k := by nlinarith
      _ = (1 - q) ^ (k+1) := by ring
end stoch

theorem cover_tail_geometric (P : Matrix V V ℝ) (hP : IsStochastic P) (L : ℕ) (q : ℝ)
    (hq : 0 < q)
    (hcov : ∀ x, ∃ ℓ ≤ L, ∃ ω : Fin (ℓ+1) → V, ω 0 = x ∧ (∀ y, ∃ i, ω i = y) ∧
      q ≤ pathWeight P ω) (x : V) :
    (∀ t, coverTailProb P x t ≤ (1 - q) ^ (t / (L+1))) ∧
    Summable (coverTailProb P x) ∧ expCoverTime P x ≤ (L+1) / q := by
  obtain ⟨ℓ0, -, ω0, -, -, hw0⟩ := hcov x
  have hq1 : q ≤ 1 := hw0.trans (pathWeight_le_one' hP ω0)
  have hr0 : 0 ≤ 1 - q := by linarith
  have hb : ∀ t, coverTailProb P x t ≤ (1 - q) ^ (t / (L+1)) := by
    intro t
    rw [coverTail_eq_gCov]
    exact (gCov_anti hP (Nat.div_mul_le_self t (L+1)) ∅ x).trans (gCov_geom hP L q hcov hq _ ∅ x)
  have hnn : ∀ t, 0 ≤ coverTailProb P x t := fun t => by
    rw [coverTail_eq_gCov]; exact gCov_nonneg hP t ∅ x
  have hanti : ∀ s t, s ≤ t → coverTailProb P x t ≤ coverTailProb P x s := fun s t h => by
    rw [coverTail_eq_gCov, coverTail_eq_gCov]; exact gCov_anti hP h ∅ x
  have hblock : ∀ m, ∑ i ∈ Finset.range (m * (L+1)), coverTailProb P x i ≤
      ∑ i ∈ Finset.range m, ((L:ℝ)+1) * (1 - q) ^ i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [add_mul, one_mul, Finset.sum_range_add, Finset.sum_range_succ (fun i => ((L:ℝ)+1) * (1 - q) ^ i)]
      refine add_le_add ih ?_
      calc ∑ j ∈ Finset.range (L+1), coverTailProb P x (m * (L+1) + j)
          ≤ ∑ j ∈ Finset.range (L+1), (1 - q) ^ m := Finset.sum_le_sum (fun j _ => by
            refine (hanti _ _ (Nat.le_add_right _ j)).trans ?_
            have := hb (m * (L+1))
            rwa [Nat.mul_div_cancel _ (Nat.succ_pos L)] at this)
        _ = ((L:ℝ)+1) * (1 - q) ^ m := by simp
  have hsum : ∀ n, ∑ i ∈ Finset.range n, coverTailProb P x i ≤ ((L:ℝ)+1) / q := by
    intro n
    have hn : n ≤ (n+1) * (L+1) := by nlinarith
    calc ∑ i ∈ Finset.range n, coverTailProb P x i
        ≤ ∑ i ∈ Finset.range ((n+1) * (L+1)), coverTailProb P x i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (fun i _ _ => hnn i)
      _ ≤ ∑ i ∈ Finset.range (n+1), ((L:ℝ)+1) * (1 - q) ^ i := hblock _
      _ = ((L:ℝ)+1) * ∑ i ∈ Finset.Ico 0 (n+1), (1 - q) ^ i := by
          rw [Finset.mul_sum, Finset.range_eq_Ico]
      _ ≤ ((L:ℝ)+1) * ((1 - q) ^ 0 / (1 - (1 - q))) := by
          refine mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hr0 (by linarith)) (by positivity)
      _ = ((L:ℝ)+1) / q := by simp [div_eq_mul_inv]
  exact ⟨hb, summable_of_sum_range_le hnn hsum, Real.tsum_le_of_sum_range_le hnn hsum⟩

theorem sum_snoc_split {n : ℕ} (f : (Fin (n+2) → V) → ℝ) :
    ∑ ω, f ω = ∑ ω' : Fin (n+1) → V, ∑ a, f (Fin.snoc ω' a) := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.snocEquiv (fun _ => V)) _ _ (fun _ => rfl)).symm

theorem pathWeight_snoc (P : Matrix V V ℝ) {n : ℕ} (ω' : Fin (n+1) → V) (a : V) :
    pathWeight P (Fin.snoc ω' a : Fin (n+2) → V) = pathWeight P ω' * P (ω' (Fin.last n)) a := by
  simp only [pathWeight, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
  · simp

/-! ### The random walk on a graph -/

theorem walk_stochastic (H : SimpleGraph V) : IsStochastic (walk H) := by
  classical
  unfold walk graphWalk
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · by_cases h : H.degree x = 0
    · simp [h]
    · simp only [h, if_false]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have : (Finset.univ.filter (fun y => H.Adj x y)) = H.neighborFinset x := by
        ext y; simp
      rw [this, SimpleGraph.card_neighborFinset_eq_degree]
      field_simp

theorem walk_pos_of_adj (H : SimpleGraph V) {x y : V} (h : H.Adj x y) : 0 < walk H x y := by
  classical
  have hd : H.degree x ≠ 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_ne_zero_of_mem (by simpa using h)
  unfold walk graphWalk
  rw [if_neg (by convert hd), if_pos h]
  positivity

theorem covering_walk_exists (H : SimpleGraph V) (hc : H.Connected) (x : V) :
    ∃ ℓ, ∃ ω : Fin (ℓ+1) → V, ω 0 = x ∧ (∀ y, ∃ i, ω i = y) ∧
      0 < pathWeight (walk H) ω := by
  classical
  have hW : ∀ S : Finset V, ∃ z, ∃ W : H.Walk x z, ∀ y ∈ S, y ∈ W.support := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨x, SimpleGraph.Walk.nil, by simp⟩
    | insert y S _ ih =>
      obtain ⟨z, W, hW⟩ := ih
      obtain ⟨p⟩ := hc.preconnected z y
      refine ⟨y, W.append p, fun u hu => ?_⟩
      rw [SimpleGraph.Walk.mem_support_append_iff]
      rcases Finset.mem_insert.1 hu with h | h
      · right; rw [h]; exact SimpleGraph.Walk.end_mem_support p
      · left; exact hW u h
  obtain ⟨z, W, hW⟩ := hW Finset.univ
  refine ⟨W.length, fun i => W.getVert i.val, by simp, fun y => ?_, ?_⟩
  · obtain ⟨n, hn, hle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 (hW y (Finset.mem_univ y))
    exact ⟨⟨n, Nat.lt_succ_of_le hle⟩, hn⟩
  · unfold pathWeight
    refine Finset.prod_pos (fun i _ => ?_)
    exact walk_pos_of_adj H (W.adj_getVert_succ i.isLt)

theorem cover_summable_aux (H : SimpleGraph V) (hc : H.Connected) (x : V) :
    ∃ L : ℕ, ∃ q : ℝ, 0 < q ∧ ∀ x, ∃ ℓ ≤ L, ∃ ω : Fin (ℓ+1) → V, ω 0 = x ∧
      (∀ y, ∃ i, ω i = y) ∧ q ≤ pathWeight (walk H) ω := by
  choose ℓ ω h0 hcv hpos using covering_walk_exists H hc
  have hne : (Finset.univ : Finset V).Nonempty := ⟨x, Finset.mem_univ x⟩
  refine ⟨Finset.univ.sup ℓ, Finset.univ.inf' hne (fun y => pathWeight (walk H) (ω y)), ?_, ?_⟩
  · rw [Finset.lt_inf'_iff]; exact fun y _ => hpos y
  · intro y
    exact ⟨ℓ y, Finset.le_sup (Finset.mem_univ y), ω y, h0 y, hcv y,
      Finset.inf'_le _ (Finset.mem_univ y)⟩

theorem lastAt_le (H : SimpleGraph V) (x v : V) (t : ℕ) :
    lastAt H x v (t+1) ≤ coverTailProb (walk H) x t := by
  classical
  have hP := walk_stochastic H
  unfold lastAt coverTailProb
  rw [sum_snoc_split]
  refine Finset.sum_le_sum (fun ω' _ => ?_)
  simp only [pathWeight_snoc]
  by_cases h : ω' 0 = x ∧ ∃ y, ∀ i, ω' i ≠ y
  · rw [if_pos h]
    calc ∑ a, (if (Fin.snoc ω' a : Fin (t+2) → V) 0 = x ∧ (Fin.snoc ω' a : Fin (t+2) → V) (Fin.last (t+1)) = v ∧
          (∀ i : Fin (t+2), i.val < t+1 → (Fin.snoc ω' a : Fin (t+2) → V) i ≠ v) ∧
          (∀ y, y ≠ v → ∃ i : Fin (t+2), i.val < t+1 ∧ (Fin.snoc ω' a : Fin (t+2) → V) i = y)
          then pathWeight (walk H) ω' * walk H (ω' (Fin.last t)) a else 0)
        ≤ ∑ a, pathWeight (walk H) ω' * walk H (ω' (Fin.last t)) a :=
          Finset.sum_le_sum (fun a _ => by
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (pathWeight_nonneg' hP _) (hP.1 _ _))
      _ = pathWeight (walk H) ω' := by rw [← Finset.mul_sum, hP.2, mul_one]
  · rw [if_neg h]
    refine le_of_eq (Finset.sum_eq_zero (fun a _ => ?_))
    rw [if_neg]
    rintro ⟨h0, hl, hv, -⟩
    apply h
    refine ⟨?_, v, fun i => ?_⟩
    · have : (Fin.snoc ω' a : Fin (t+2) → V) 0 = ω' 0 := by
        rw [show (0 : Fin (t+2)) = (0 : Fin (t+1)).castSucc from rfl, Fin.snoc_castSucc]
      rw [← this]; exact h0
    · have := hv i.castSucc (by simp; omega)
      rwa [Fin.snoc_castSucc] at this

theorem cover_summable_proof (H : SimpleGraph V) (hc : H.Connected) (x : V) :
    Summable (MarkovMixing.coverTailProb (walk H) x) ∧ (∀ v, Summable (lastAt H x v)) := by
  obtain ⟨L, q, hq, hcov⟩ := cover_summable_aux H hc x
  have hP := walk_stochastic H
  have hs := (cover_tail_geometric (walk H) hP L q hq hcov x).2.1
  refine ⟨hs, fun v => ?_⟩
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun t => ?_) (fun t => lastAt_le H x v t) hs
  classical
  unfold lastAt
  exact Finset.sum_nonneg (fun ω _ => by split_ifs; exact pathWeight_nonneg' hP ω; exact le_rfl)

/-! ### Lemma 5 -/

theorem walk_eq (H : SimpleGraph V) [DecidableRel H.Adj] (x y : V) (hx : 0 < H.degree x) :
    walk H x y = if H.Adj x y then ((H.degree x : ℝ))⁻¹ else 0 := by
  unfold walk graphWalk
  rw [if_neg (by convert hx.ne')]
  congr
  funext a; exact Subsingleton.elim _ _

theorem degree_pos_of_connected (H : SimpleGraph V) [DecidableRel H.Adj] (hc : H.Connected)
    (hn : 2 ≤ Fintype.card V) (x : V) : 0 < H.degree x := by
  obtain ⟨y, hy⟩ : ∃ y, y ≠ x := by
    by_contra h; push Not at h
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.2 (fun a b => by rw [h a, h b])
    omega
  exact SimpleGraph.Reachable.degree_pos_left hy.symm (hc.preconnected x y)

theorem first_step (P : Matrix V V ℝ) {t : ℕ} (v : V) (Q : (Fin (t+1) → V) → Prop)
    [DecidablePred Q] :
    ∑ ω : Fin (t+2) → V, (if ω 0 = v ∧ Q (Fin.tail ω) then pathWeight P ω else 0) =
      ∑ y, P v y * ∑ ω' : Fin (t+1) → V, (if ω' 0 = y ∧ Q ω' then pathWeight P ω' else 0) := by
  rw [sum_cons_split]
  simp only [Fin.cons_zero, Fin.tail_cons, pathWeight_cons]
  rw [Finset.sum_eq_single v]
  · simp only [true_and]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ω' _ => ?_)
    rw [Finset.sum_eq_single (ω' 0)]
    · by_cases h : Q ω'
      · rw [if_pos h, if_pos ⟨rfl, h⟩]
      · rw [if_neg h, if_neg (fun h' => h h'.2), mul_zero]
    · intro b _ hb
      rw [if_neg (fun h => hb h.1.symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    exact Finset.sum_eq_zero (fun ω' _ => by rw [if_neg (fun h => hb h.1)])
  · intro h; exact absurd (Finset.mem_univ _) h

noncomputable def Dsum (P : Matrix V V ℝ) (v : V) (t : ℕ) : ℝ :=
  ∑ ω : Fin (t+2) → V, if ω 0 = v ∧ (∀ i, i ≠ 0 → ω i ≠ v) ∧
    (∀ y, y ≠ v → ∃ i, i ≠ 0 ∧ ω i = y) then pathWeight P ω else 0

theorem stepA (P : Matrix V V ℝ) (v : V) (t : ℕ) :
    ∑ y, P v y * coverTailProb P y t = coverTailProb P v (t+1) + Dsum P v t := by
  unfold coverTailProb Dsum
  rw [← first_step P v (fun ω' => ∃ z, ∀ i, ω' i ≠ z), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases h0 : ω 0 = v
  · have htail : (∃ z, ∀ i, Fin.tail ω i ≠ z) ↔ ∃ z, ∀ i, i ≠ 0 → ω i ≠ z := by
      constructor
      · rintro ⟨z, hz⟩; refine ⟨z, fun i hi => ?_⟩
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
        exact hz j
      · rintro ⟨z, hz⟩; exact ⟨z, fun i => hz i.succ (Fin.succ_ne_zero i)⟩
    simp only [h0, true_and]
    simp only [htail]
    by_cases hA : ∃ z, ∀ i, ω i ≠ z
    · have hB : ∃ z, ∀ i, i ≠ 0 → ω i ≠ z := by
        obtain ⟨z, hz⟩ := hA; exact ⟨z, fun i _ => hz i⟩
      have hD : ¬ ((∀ i, i ≠ 0 → ω i ≠ v) ∧ ∀ y, y ≠ v → ∃ i, i ≠ 0 ∧ ω i = y) := by
        rintro ⟨-, hD⟩
        obtain ⟨z, hz⟩ := hA
        by_cases hzv : z = v
        · exact hz 0 (h0.trans hzv.symm)
        · obtain ⟨i, -, hi⟩ := hD z hzv; exact hz i hi
      rw [if_pos hB, if_pos hA, if_neg hD, add_zero]
    · rw [if_neg hA, zero_add]
      by_cases hB : ∃ z, ∀ i, i ≠ 0 → ω i ≠ z
      · have hD : (∀ i, i ≠ 0 → ω i ≠ v) ∧ ∀ y, y ≠ v → ∃ i, i ≠ 0 ∧ ω i = y := by
          push Not at hA
          obtain ⟨z, hz⟩ := hB
          obtain ⟨k, hk⟩ := hA z
          have hk0 : k = 0 := by by_contra hne; exact hz k hne hk
          have hzv : z = v := by rw [← hk, hk0, h0]
          subst hzv
          refine ⟨hz, fun y hy => ?_⟩
          obtain ⟨i, hi⟩ := hA y
          refine ⟨i, fun hi0 => hy ?_, hi⟩
          rw [← hi, hi0, h0]
        rw [if_pos hB, if_pos hD]
      · have hD : ¬ ((∀ i, i ≠ 0 → ω i ≠ v) ∧ ∀ y, y ≠ v → ∃ i, i ≠ 0 ∧ ω i = y) :=
          fun hD => hB ⟨v, hD.1⟩
        rw [if_neg hB, if_neg hD]
  · simp [h0]

theorem rev_comp_cons {n : ℕ} (a : V) (ω' : Fin (n+1) → V) :
    (Fin.cons a ω' : Fin (n+2) → V) ∘ Fin.rev = Fin.snoc (ω' ∘ Fin.rev) a := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp [Fin.rev_castSucc]

theorem pathWeight_rev (P : Matrix V V ℝ) (d : V → ℝ)
    (hbal : ∀ a b, d a * P a b = d b * P b a) :
    ∀ (n : ℕ) (ω : Fin (n+1) → V),
      d (ω 0) * pathWeight P ω = d (ω (Fin.last n)) * pathWeight P (ω ∘ Fin.rev)
  | 0, ω => by
    have : ω ∘ Fin.rev = ω := by funext i; rw [Fin.fin_one_eq_zero i]; rfl
    rw [this]; rfl
  | n+1, ω => by
    obtain ⟨a, ω', rfl⟩ : ∃ a ω', ω = (Fin.cons a ω' : Fin (n+2) → V) :=
      ⟨ω 0, Fin.tail ω, (Fin.cons_self_tail ω).symm⟩
    have ih := pathWeight_rev P d hbal n ω'
    rw [rev_comp_cons, pathWeight_cons, pathWeight_snoc, Fin.cons_zero]
    have hl : (Fin.cons a ω' : Fin (n+2) → V) (Fin.last (n+1)) = ω' (Fin.last n) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    have h2 : (ω' ∘ Fin.rev) (Fin.last n) = ω' 0 := by simp
    rw [hl, h2]
    calc d a * (P a (ω' 0) * pathWeight P ω') = (d a * P a (ω' 0)) * pathWeight P ω' := by ring
      _ = (d (ω' 0) * P (ω' 0) a) * pathWeight P ω' := by rw [hbal]
      _ = P (ω' 0) a * (d (ω' 0) * pathWeight P ω') := by ring
      _ = P (ω' 0) a * (d (ω' (Fin.last n)) * pathWeight P (ω' ∘ Fin.rev)) := by rw [ih]
      _ = _ := by ring

theorem lt_iff_rev_ne_zero {t : ℕ} (i : Fin (t+2)) : i.val < t+1 ↔ Fin.rev i ≠ 0 := by
  rw [Ne, Fin.ext_iff, Fin.val_rev, Fin.val_zero]; omega

theorem stepB (H : SimpleGraph V) [DecidableRel H.Adj] (hpos : ∀ x, 0 < H.degree x)
    (v : V) (t : ℕ) :
    (H.degree v : ℝ) * Dsum (walk H) v t = ∑ x, (H.degree x : ℝ) * lastAt H x v (t+1) := by
  have hbal : ∀ a b, (H.degree a : ℝ) * walk H a b = (H.degree b : ℝ) * walk H b a := by
    intro a b
    rw [walk_eq H a b (hpos a), walk_eq H b a (hpos b)]
    have ha : (H.degree a : ℝ) ≠ 0 := by exact_mod_cast (hpos a).ne'
    have hb : (H.degree b : ℝ) ≠ 0 := by exact_mod_cast (hpos b).ne'
    by_cases h : H.Adj a b
    · rw [if_pos h, if_pos h.symm, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]
    · rw [if_neg h, if_neg (fun h' => h h'.symm), mul_zero, mul_zero]
  unfold Dsum lastAt
  rw [Finset.mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hR : ∀ w : Fin (t+2) → V, (∑ x, (H.degree x : ℝ) * (if w 0 = x ∧ w (Fin.last (t+1)) = v ∧
      (∀ i : Fin (t+2), i.val < t+1 → w i ≠ v) ∧
      (∀ y, y ≠ v → ∃ i : Fin (t+2), i.val < t+1 ∧ w i = y) then pathWeight (walk H) w else 0)) =
      if w (Fin.last (t+1)) = v ∧ (∀ i : Fin (t+2), i.val < t+1 → w i ≠ v) ∧
        (∀ y, y ≠ v → ∃ i : Fin (t+2), i.val < t+1 ∧ w i = y)
      then (H.degree (w 0) : ℝ) * pathWeight (walk H) w else 0 := by
    intro w
    rw [Finset.sum_eq_single (w 0)]
    · by_cases h : w (Fin.last (t+1)) = v ∧ (∀ i : Fin (t+2), i.val < t+1 → w i ≠ v) ∧
        (∀ y, y ≠ v → ∃ i : Fin (t+2), i.val < t+1 ∧ w i = y)
      · rw [if_pos ⟨rfl, h⟩, if_pos h]
      · rw [if_neg (fun h' => h h'.2), if_neg h, mul_zero]
    · intro b _ hb; rw [if_neg (fun h => hb h.1.symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl (fun w _ => hR w)]
  have hinv : Function.Involutive (fun ω : Fin (t+2) → V => ω ∘ Fin.rev) :=
    fun ω => by funext i; simp
  refine Fintype.sum_bijective (fun ω : Fin (t+2) → V => ω ∘ Fin.rev) hinv.bijective _ _
    (fun ω => ?_)
  simp only [Function.comp_apply, Fin.rev_last, Fin.rev_zero]
  have hiff : ((ω 0 = v ∧ (∀ i, i ≠ 0 → ω i ≠ v) ∧ (∀ y, y ≠ v → ∃ i, i ≠ 0 ∧ ω i = y))) ↔
      (ω 0 = v ∧ (∀ i : Fin (t+2), i.val < t+1 → ω (Fin.rev i) ≠ v) ∧
        (∀ y, y ≠ v → ∃ i : Fin (t+2), i.val < t+1 ∧ ω (Fin.rev i) = y)) := by
    simp only [lt_iff_rev_ne_zero]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, fun i hi => h2 _ hi, fun y hy => ?_⟩
      obtain ⟨j, hj, hj2⟩ := h3 y hy
      exact ⟨Fin.rev j, by simpa using hj, by simpa using hj2⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, fun i hi => ?_, fun y hy => ?_⟩
      · have := h2 (Fin.rev i) (by simpa using hi); simpa using this
      · obtain ⟨j, hj, hj2⟩ := h3 y hy; exact ⟨Fin.rev j, hj, hj2⟩
  by_cases h : ω 0 = v ∧ (∀ i, i ≠ 0 → ω i ≠ v) ∧ (∀ y, y ≠ v → ∃ i, i ≠ 0 ∧ ω i = y)
  · rw [if_pos h, if_pos (hiff.1 h)]
    have := pathWeight_rev (walk H) (fun a => (H.degree a : ℝ)) hbal (t+1) ω
    try simp only at this
    rw [h.1] at this
    have hr : Fin.rev (0 : Fin (t+2)) = Fin.last (t+1) := by ext; simp
    rw [this]
    congr 2
    all_goals first | (simp [hr]) | (exact Subsingleton.elim _ _) | (subst_vars; rfl) | skip
  · rw [if_neg h, if_neg (fun h' => h (hiff.2 h')), mul_zero]

theorem coverTail_zero_of_two (P : Matrix V V ℝ) (hn : 2 ≤ Fintype.card V) (v : V) :
    coverTailProb P v 0 = 1 := by
  rw [coverTail_eq_gCov]
  show (if insert v (∅ : Finset V) = Finset.univ then (0:ℝ) else 1) = 1
  rw [if_neg]
  intro h
  have := congrArg Finset.card h
  rw [Finset.card_univ, Finset.insert_empty, Finset.card_singleton] at this
  omega

theorem lastAt_zero_of_two (H : SimpleGraph V) (hn : 2 ≤ Fintype.card V) (x v : V) :
    lastAt H x v 0 = 0 := by
  classical
  obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
  unfold lastAt
  apply Finset.sum_eq_zero
  intro w _
  split_ifs with h
  · obtain ⟨i, hi, -⟩ := h.2.2.2 y hy
    exact absurd hi (Nat.not_lt_zero _)
  · rfl

theorem lemma5_proof (H : SimpleGraph V) [DecidableRel H.Adj] (hc : H.Connected)
    (hn : 2 ≤ Fintype.card V) (v : V) :
    (H.degree v : ℝ) + (∑ y ∈ H.neighborFinset v, CoverTime537.SpecifiedStart.cover H y) -
      (H.degree v : ℝ) * CoverTime537.SpecifiedStart.cover H v =
      ∑ x : V, (H.degree x : ℝ) * CoverTime537.SpecifiedStart.lastProb H x v := by
  have hpos := degree_pos_of_connected H hc hn
  have hs := fun x => cover_summable_proof H hc x
  have hnb : ∑ y ∈ H.neighborFinset v, cover H y =
      (H.degree v : ℝ) * ∑ y, walk H v y * cover H y := by
    rw [Finset.mul_sum, SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [walk_eq H v y (hpos v)]
    have hd : (H.degree v : ℝ) ≠ 0 := by exact_mod_cast (hpos v).ne'
    split_ifs with h
    · rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
    · simp
  have hstep : ∀ t, coverTailProb (walk H) v (t+1) + Dsum (walk H) v t =
      ∑ y, walk H v y * coverTailProb (walk H) y t := fun t => (stepA _ v t).symm
  have h1 : Summable (fun t => ∑ y, walk H v y * coverTailProb (walk H) y t) :=
    summable_sum (fun y _ => (hs y).1.mul_left _)
  have h2 : Summable (fun t => coverTailProb (walk H) v (t+1)) :=
    (summable_nat_add_iff 1).2 (hs v).1
  have hDs : Summable (Dsum (walk H) v) := by
    have : Dsum (walk H) v = fun t => (∑ y, walk H v y * coverTailProb (walk H) y t) -
        coverTailProb (walk H) v (t+1) := by
      funext t; rw [← hstep]; ring
    rw [this]; exact h1.sub h2
  have hw : ∑ y, walk H v y * cover H y =
      ∑' t, coverTailProb (walk H) v (t+1) + ∑' t, Dsum (walk H) v t := by
    rw [← Summable.tsum_add h2 hDs]
    simp_rw [hstep]
    rw [Summable.tsum_finsetSum (fun y _ => (hs y).1.mul_left _)]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    unfold cover expCoverTime
    exact ((hs y).1.tsum_mul_left _).symm
  have hCv : cover H v = 1 + ∑' t, coverTailProb (walk H) v (t+1) := by
    unfold cover expCoverTime
    rw [(hs v).1.tsum_eq_zero_add, coverTail_zero_of_two _ hn]
  have hR : ∑ x : V, (H.degree x : ℝ) * lastProb H x v =
      (H.degree v : ℝ) * ∑' t, Dsum (walk H) v t := by
    have hl : ∀ x, lastProb H x v = ∑' t, lastAt H x v (t+1) := by
      intro x
      unfold lastProb
      rw [((hs x).2 v).tsum_eq_zero_add, lastAt_zero_of_two H hn, zero_add]
    have hls : ∀ x, Summable (fun t => lastAt H x v (t+1)) :=
      fun x => (summable_nat_add_iff 1).2 ((hs x).2 v)
    simp_rw [hl]
    rw [← hDs.tsum_mul_left]
    simp_rw [stepB H hpos v]
    rw [Summable.tsum_finsetSum (fun x _ => (hls x).mul_left _)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    exact ((hls x).tsum_mul_left _).symm
  rw [hR, hnb, hw, hCv]
  ring

end CoverTime537.SpecifiedStart.Walk

theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (hP : MarkovMixing.IsStochastic P) (L : ℕ) (q : ℝ) (hq : 0 < q)
    (hcov : ∀ x, ∃ ℓ ≤ L, ∃ ω : Fin (ℓ+1) → V, ω 0 = x ∧ (∀ y, ∃ i, ω i = y) ∧
      q ≤ MarkovMixing.pathWeight P ω) (x : V) :
    (∀ t, MarkovMixing.coverTailProb P x t ≤ (1 - q) ^ (t / (L+1))) ∧
    Summable (MarkovMixing.coverTailProb P x) ∧
    MarkovMixing.expCoverTime P x ≤ (L+1) / q :=
  CoverTime537.SpecifiedStart.Walk.cover_tail_geometric P hP L q hq hcov x
