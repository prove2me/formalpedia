-- Prove2me | solution 1 for HolmesPeres2026.coverTime_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T10:17:40.229651+00:00
-- url     : https://prove2.me/submissions/a2ab7854-2f11-4490-b1d4-a4450ec92434

import Definitions.hex_79.hex_6c.Def_HolmesPeres2026_Defs
import Mathlib

namespace HolmesPeres2026.CoverAux

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weight of the length-`t` paths from `y` that, together with the already visited set `S`,
do not visit every state. -/
noncomputable def U (P : V → V → ℝ) (t : ℕ) (S : Finset V) (y : V) : ℝ :=
  ∑ ω : Fin (t + 1) → V,
    if ω 0 = y ∧ ¬ ∀ v, v ∈ S ∨ ∃ i, ω i = v then pathWeight P ω else 0

lemma U_zero (P : V → V → ℝ) (S : Finset V) (y : V) :
    U P 0 S y = if insert y S = univ then 0 else 1 := by
  unfold U
  rw [Finset.sum_eq_single (fun _ => y)]
  · have hcov : (∀ v, v ∈ S ∨ ∃ i : Fin 1, (fun _ => y) i = v) ↔ insert y S = univ := by
      constructor
      · intro h
        ext v
        simp only [mem_insert, mem_univ, iff_true]
        rcases h v with h | ⟨_, h⟩
        · exact Or.inr h
        · exact Or.inl h.symm
      · intro h v
        have : v ∈ insert y S := h ▸ mem_univ v
        rcases mem_insert.1 this with h | h
        · exact Or.inr ⟨0, h.symm⟩
        · exact Or.inl h
    by_cases hS : insert y S = univ
    · rw [if_pos hS, if_neg (fun h => h.2 (hcov.2 hS))]
    · rw [if_neg hS, if_pos ⟨rfl, fun h => hS (hcov.1 h)⟩]
      simp [pathWeight]
  · intro ω _ hω
    rw [if_neg]
    rintro ⟨h0, -⟩
    apply hω
    funext i
    rw [show i = 0 from Subsingleton.elim (α := Fin 1) i 0, h0]
  · simp

lemma pathWeight_cons (P : V → V → ℝ) {t : ℕ} (y : V) (ω : Fin (t + 1) → V) :
    pathWeight P (Fin.cons y ω : Fin (t + 2) → V) = P y (ω 0) * pathWeight P ω := by
  unfold pathWeight
  rw [Fin.prod_univ_succ]
  congr 1

lemma cov_cons {t : ℕ} (S : Finset V) (y : V) (ω : Fin (t + 1) → V) :
    (∀ v, v ∈ S ∨ ∃ i, (Fin.cons y ω : Fin (t + 2) → V) i = v) ↔
      ∀ v, v ∈ insert y S ∨ ∃ i, ω i = v := by
  refine forall_congr' fun v => ?_
  simp only [Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, mem_insert]
  constructor
  · rintro (h | h | h)
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h.symm)
    · exact Or.inr h
  · rintro ((h | h) | h)
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

lemma U_succ (P : V → V → ℝ) (t : ℕ) (S : Finset V) (y : V) :
    U P (t + 1) S y = ∑ z, P y z * U P t (insert y S) z := by
  unfold U
  rw [← (Fin.consEquiv fun _ : Fin (t + 2) => V).sum_comp]
  rw [Fintype.sum_prod_type]
  have hce : ∀ p : V × (Fin (t + 1) → V),
      (Fin.consEquiv fun _ : Fin (t + 2) => V) p = Fin.cons p.1 p.2 := fun _ => rfl
  simp only [hce, Fin.cons_zero, cov_cons, pathWeight_cons]
  rw [Finset.sum_eq_single y]
  · simp only [true_and]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (ω 0)]
    · by_cases h : ∀ v, v ∈ insert y S ∨ ∃ i, ω i = v <;> simp [h]
    · intro z _ hz
      simp [Ne.symm hz]
    · simp
  · intro a _ ha
    simp [ha]
  · simp

variable {P : V → V → ℝ}

lemma U_nonneg (hP : IsStochastic P) (t : ℕ) (S : Finset V) (y : V) : 0 ≤ U P t S y := by
  unfold U
  refine Finset.sum_nonneg fun ω _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun i _ => hP.1 _ _
  · exact le_rfl

lemma U_le_one (hP : IsStochastic P) (t : ℕ) : ∀ (S : Finset V) (y : V), U P t S y ≤ 1 := by
  induction t with
  | zero => intro S y; rw [U_zero]; split_ifs <;> norm_num
  | succ t ih =>
    intro S y
    rw [U_succ]
    calc ∑ z, P y z * U P t (insert y S) z ≤ ∑ z, P y z * 1 :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih _ _) (hP.1 _ _)
      _ = 1 := by simp [hP.2 y]

lemma U_full (t : ℕ) : ∀ (S : Finset V) (y : V), insert y S = univ → U P t S y = 0 := by
  induction t with
  | zero => intro S y h; rw [U_zero, if_pos h]
  | succ t ih =>
    intro S y h
    rw [U_succ]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [ih _ _ (eq_univ_of_forall fun v => ?_), mul_zero]
    exact mem_insert_of_mem (h ▸ mem_univ v)

lemma U_anti_set (hP : IsStochastic P) (t : ℕ) :
    ∀ (S S' : Finset V) (y : V), S ⊆ S' → U P t S' y ≤ U P t S y := by
  induction t with
  | zero =>
    intro S S' y h
    rw [U_zero, U_zero]
    by_cases h1 : insert y S = univ
    · have h2 : insert y S' = univ :=
        eq_univ_of_forall fun v => insert_subset_insert y h (h1 ▸ mem_univ v)
      simp [h1, h2]
    · split_ifs <;> norm_num
  | succ t ih =>
    intro S S' y h
    rw [U_succ, U_succ]
    exact Finset.sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (ih _ _ _ (insert_subset_insert y h)) (hP.1 _ _)

lemma U_insert_self (t : ℕ) (S : Finset V) (y : V) : U P t (insert y S) y = U P t S y := by
  cases t with
  | zero => rw [U_zero, U_zero, insert_idem]
  | succ t => rw [U_succ, U_succ, insert_idem]

lemma U_succ_le (hP : IsStochastic P) (t : ℕ) :
    ∀ (S : Finset V) (y : V), U P (t + 1) S y ≤ U P t S y := by
  induction t with
  | zero =>
    intro S y
    by_cases h : insert y S = univ
    · rw [U_full _ _ _ h, U_full _ _ _ h]
    · rw [U_zero, if_neg h]
      exact U_le_one hP _ _ _
  | succ t ih =>
    intro S y
    rw [U_succ, U_succ (t := t)]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih _ _) (hP.1 _ _)

lemma U_antitone (hP : IsStochastic P) (S : Finset V) (y : V) :
    Antitone fun t => U P t S y :=
  antitone_nat_of_succ_le fun t => U_succ_le hP t S y

lemma U_add_le (hP : IsStochastic P) (s : ℕ) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ (S : Finset V) (y : V), U P s S y ≤ c) (t : ℕ) :
    ∀ (S : Finset V) (y : V), U P (t + s) S y ≤ U P t S y * c := by
  induction t with
  | zero =>
    intro S y
    by_cases h : insert y S = univ
    · rw [zero_add, U_full _ _ _ h, U_full _ _ _ h, zero_mul]
    · rw [zero_add, U_zero, if_neg h, one_mul]
      exact hc S y
  | succ t ih =>
    intro S y
    rw [show t + 1 + s = (t + s) + 1 by omega, U_succ, U_succ, Finset.sum_mul]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih _ _) (hP.1 _ _)

lemma U_mul_le (hP : IsStochastic P) (N : ℕ) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ (S : Finset V) (y : V), U P N S y ≤ c) (k : ℕ) :
    ∀ (S : Finset V) (y : V), U P (k * N) S y ≤ c ^ k := by
  induction k with
  | zero => intro S y; simpa using U_le_one hP 0 S y
  | succ k ih =>
    intro S y
    rw [Nat.succ_mul, pow_succ]
    calc U P (k * N + N) S y ≤ U P (k * N) S y * c := U_add_le hP N c hc0 hc _ _ _
      _ ≤ c ^ k * c := mul_le_mul_of_nonneg_right (ih _ _) hc0

lemma exists_U_lt_one_of_path (hP : IsStochastic P) (z : V) (n : ℕ) :
    ∀ (S : Finset V) (y : V), 0 < (Matrix.of P ^ n) y z →
      (∃ t, U P t (insert z S) z < 1) → ∃ t, U P t S y < 1 := by
  induction n with
  | zero =>
    intro S y hyz hz
    have : y = z := by
      by_contra hne
      simp [Matrix.one_apply_ne hne] at hyz
    subst this
    obtain ⟨t, ht⟩ := hz
    exact ⟨t, by rwa [U_insert_self] at ht⟩
  | succ n ih =>
    intro S y hyz hz
    rw [pow_succ', Matrix.mul_apply] at hyz
    obtain ⟨w, -, hw⟩ : ∃ w ∈ univ, 0 < Matrix.of P y w * (Matrix.of P ^ n) w z := by
      by_contra hcon
      push_neg at hcon
      exact absurd (Finset.sum_nonpos hcon) (not_le.2 hyz)
    have hPw : 0 < P y w := by
      rcases (hP.1 y w).lt_or_eq with h | h
      · exact h
      · simp [Matrix.of_apply, ← h] at hw
    have hnw : 0 < (Matrix.of P ^ n) w z := by
      rw [Matrix.of_apply] at hw
      exact (pos_iff_pos_of_mul_pos hw).1 hPw
    obtain ⟨t, ht⟩ := ih (insert y S) w hnw (by
      obtain ⟨t, ht⟩ := hz
      exact ⟨t, lt_of_le_of_lt (U_anti_set hP t _ _ z
        (insert_subset_insert z (subset_insert y S))) ht⟩)
    refine ⟨t + 1, ?_⟩
    rw [U_succ]
    calc ∑ v, P y v * U P t (insert y S) v < ∑ v, P y v * 1 :=
          Finset.sum_lt_sum (fun v _ => mul_le_mul_of_nonneg_left (U_le_one hP _ _ _) (hP.1 _ _))
            ⟨w, mem_univ _, mul_lt_mul_of_pos_left ht hPw⟩
      _ = 1 := by simp [hP.2 y]

lemma exists_U_lt_one (hP : IsStochastic P) (hirr : IsIrreducible P) :
    ∀ (S : Finset V) (y : V), ∃ t, U P t S y < 1 := by
  suffices h : ∀ k (S : Finset V), (univ \ S).card = k → ∀ y, ∃ t, U P t S y < 1 from
    fun S y => h _ S rfl y
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S hk y
    by_cases hfull : insert y S = univ
    · exact ⟨0, by rw [U_full _ _ _ hfull]; norm_num⟩
    · obtain ⟨z, hz⟩ : ∃ z, z ∉ insert y S := by
        by_contra hcon
        push_neg at hcon
        exact hfull (eq_univ_of_forall hcon)
      have hzS : z ∉ S := fun h => hz (mem_insert_of_mem h)
      have hlt : (univ \ insert z S).card < k := by
        rw [← hk]
        apply Finset.card_lt_card
        refine ⟨sdiff_subset_sdiff subset_rfl (subset_insert z S), fun h => ?_⟩
        have : z ∈ univ \ S := mem_sdiff.2 ⟨mem_univ z, hzS⟩
        have := h this
        simp at this
      obtain ⟨n, hn⟩ := hirr y z
      exact exists_U_lt_one_of_path hP z n S y hn (ih _ hlt (insert z S) rfl z)

lemma summable_U (hP : IsStochastic P) (hirr : IsIrreducible P) (x : V) :
    Summable fun t => U P t ∅ x := by
  choose T hT using exists_U_lt_one hP hirr
  let N : ℕ := (univ : Finset (Finset V × V)).sup (fun p => T p.1 p.2) + 1
  have hN : ∀ (S : Finset V) (y : V), U P N S y < 1 := by
    intro S y
    refine lt_of_le_of_lt (U_antitone hP S y ?_) (hT S y)
    have : T S y ≤ (univ : Finset (Finset V × V)).sup (fun p => T p.1 p.2) :=
      Finset.le_sup (f := fun p : Finset V × V => T p.1 p.2) (mem_univ (S, y))
    omega
  have hne : (univ : Finset (Finset V × V)).Nonempty := ⟨(∅, x), mem_univ _⟩
  let c0 : ℝ := (univ : Finset (Finset V × V)).sup' hne (fun p => U P N p.1 p.2)
  have hc0 : c0 < 1 := (Finset.sup'_lt_iff hne).2 fun p _ => hN p.1 p.2
  have hcU : ∀ (S : Finset V) (y : V), U P N S y ≤ c0 := fun S y =>
    Finset.le_sup' (f := fun p : Finset V × V => U P N p.1 p.2) (mem_univ (S, y))
  let c : ℝ := max c0 (1 / 2)
  have hc1 : c < 1 := max_lt hc0 (by norm_num)
  have hcpos : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hcU' : ∀ (S : Finset V) (y : V), U P N S y ≤ c := fun S y =>
    (hcU S y).trans (le_max_left _ _)
  have hNpos : N ≠ 0 := Nat.succ_ne_zero _
  let ρ : ℝ := c ^ ((N : ℝ)⁻¹)
  have hρpos : 0 < ρ := Real.rpow_pos_of_pos hcpos _
  have hρ1 : ρ < 1 := Real.rpow_lt_one hcpos.le hc1 (by positivity)
  have hρN : ρ ^ N = c := Real.rpow_inv_natCast_pow hcpos.le hNpos
  have hbound : ∀ t, U P t ∅ x ≤ c⁻¹ * ρ ^ t := by
    intro t
    have h1 : U P t ∅ x ≤ U P (t / N * N) ∅ x := U_antitone hP ∅ x (Nat.div_mul_le_self t N)
    have h2 : U P (t / N * N) ∅ x ≤ c ^ (t / N) := U_mul_le hP N c hcpos.le hcU' _ _ _
    have h3 : c ^ (t / N) ≤ c⁻¹ * ρ ^ t := by
      rw [← hρN, ← pow_mul]
      have hlt : t ≤ N * (t / N) + N := by
        have := Nat.lt_div_mul_add (a := t) (Nat.pos_of_ne_zero hNpos)
        rw [mul_comm]
        omega
      have : ρ ^ (N * (t / N) + N) ≤ ρ ^ t := pow_le_pow_of_le_one hρpos.le hρ1.le hlt
      rw [pow_add] at this
      rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hρpos N)]
      exact this
    exact h1.trans (h2.trans h3)
  refine Summable.of_nonneg_of_le (fun t => U_nonneg hP t ∅ x) hbound ?_
  exact (summable_geometric_of_lt_one hρpos.le hρ1).mul_left _

lemma coverTail_one_eq (x : V) (t : ℕ) : coverTail P x (fun _ => 1) t = U P t ∅ x := by
  unfold coverTail U
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have : Covered (fun _ => 1) ω ↔ ∀ v, v ∈ (∅ : Finset V) ∨ ∃ i, ω i = v := by
    unfold Covered visits
    simp only [Finset.one_le_card, Finset.filter_nonempty_iff, mem_univ, true_and,
      Finset.notMem_empty, false_or]
  by_cases h1 : ω 0 = x <;> by_cases h2 : Covered (fun _ => 1) ω <;> simp_all

end HolmesPeres2026.CoverAux

open HolmesPeres2026 HolmesPeres2026.CoverAux in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (P : V → V → ℝ) (hP : IsStochastic P)
    (hirr : IsIrreducible P) (hV : 2 ≤ Fintype.card V) (x : V) :
    1 ≤ expCover P x (fun _ => 1) := by
  have hsum : Summable fun t => coverTail P x (fun _ => 1) t := by
    simpa [coverTail_one_eq] using summable_U hP hirr x
  have h0 : coverTail P x (fun _ => 1) 0 = 1 := by
    rw [coverTail_one_eq, U_zero, if_neg]
    intro h
    have : (Finset.univ : Finset V).card ≤ 1 := by
      rw [← h]; simp
    rw [Finset.card_univ] at this
    omega
  unfold expCover
  rw [← h0]
  exact hsum.le_tsum 0 fun t _ => by
    rw [coverTail_one_eq]; exact U_nonneg hP t ∅ x
