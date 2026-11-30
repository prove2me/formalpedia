-- Prove2me | Definitions.hex_18.hex_36.Def_BQP_H
-- name    : BQP_H
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:00:23.267641+00:00
-- url     : https://prove2.me/theorems/18366d9b-f253-5bc2-ba3a-ca0970fa03dd
-- title:
--   Size reduction, rounding and class facts
-- statement:
--   Facts about the size reduction of Section 3 and the rounding of Section 4.5.
--
--   With $\varepsilon=1/(5k)$, $P=\sum_j q_jp_j$, $T=NP/\varepsilon$, $\sigma=\varepsilon P/N^2$, $D=\varepsilon P/N$: characterization of large ($p_j\ge T$), small ($p_j<\sigma$) and medium jobs; $D=N\sigma$; the rounded size $p_j'=\sigma(1+\varepsilon)^{e}$ of a medium job satisfies
--   $$p_j\le p_j'<(1+\varepsilon)p_j,\qquad e\le 5k\,(3\log_2N+2\log_2(5k)+6);$$
--   the size classes built by sorting and grouping form a valid class decomposition of the medium jobs; and the SEPT order is a permutation sorted by $q_jp_j$.
-- source:
--   Junho Hwang, A QPTAS for Stochastic Scheduling of Bernoulli Jobs, STOC 2027 submission #427, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/427.pdf, Sections 2-4 and proof of Theorem 1.1 (pp. 6-14)

import Definitions.hex_74.hex_f8.Def_BQP_A
section

open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

namespace BernoulliQPTAS.Scheduling
namespace QP

variable {N m : ℕ}

section
variable (I : Instance N m) (k : ℕ)

theorem Pq_pos (hN : 1 ≤ N) : 0 < Pq I := by
  unfold Pq
  apply Finset.sum_pos
  · intro j _; exact mul_pos (I.probability_pos j) (I.size_pos j)
  · exact ⟨⟨0, hN⟩, Finset.mem_univ _⟩

theorem Pq_cast : ((Pq I : ℚ) : ℝ) = Pm I Finset.univ := by
  unfold Pq Pm mu pr sz; push_cast; rfl

theorem epsQ_cast (hk : 1 ≤ k) : ((epsQ k : ℚ) : ℝ) = 1 / (5 * (k : ℝ)) := by
  unfold epsQ; push_cast; ring

theorem DQ_nonneg : 0 ≤ DQ I k := by
  unfold DQ epsQ
  have := (Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) =>
    (mul_pos (I.probability_pos j) (I.size_pos j)).le))
  apply div_nonneg _ (by positivity)
  apply mul_nonneg (by positivity); exact this

theorem sigmaQ_pos (hN : 1 ≤ N) (hk : 1 ≤ k) : 0 < sigmaQ I k := by
  unfold sigmaQ epsQ
  have := Pq_pos I hN
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  have hk' : (0 : ℚ) < ((5 * k : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 5 * k)
  positivity

theorem TQ_pos (hN : 1 ≤ N) (hk : 1 ≤ k) : 0 < TQ I k := by
  unfold TQ epsQ
  have := Pq_pos I hN
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  have hk' : (0 : ℚ) < ((5 * k : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 5 * k)
  positivity

theorem DQ_eq (hN : 1 ≤ N) : DQ I k = (N : ℚ) * sigmaQ I k := by
  unfold DQ sigmaQ
  have hN' : (N : ℚ) ≠ 0 := by have : (0:ℚ) < N := by exact_mod_cast hN
                               exact this.ne'
  field_simp

theorem DQ_mul (hN : 1 ≤ N) : DQ I k * (N : ℚ) = epsQ k * Pq I := by
  unfold DQ
  have hN' : (N : ℚ) ≠ 0 := by have : (0:ℚ) < N := by exact_mod_cast hN
                               exact this.ne'
  field_simp

theorem TQ_mul (hk : 1 ≤ k) : TQ I k * epsQ k = (N : ℚ) * Pq I := by
  unfold TQ
  have : epsQ k ≠ 0 := by
    unfold epsQ
    have hk' : (0 : ℚ) < ((5 * k : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 5 * k)
    positivity
  field_simp

theorem mem_largeL (j : Fin N) : j ∈ largeL I k ↔ TQ I k ≤ I.size j := by
  simp [largeL]
theorem mem_smallL (j : Fin N) : j ∈ smallL I k ↔ I.size j < TQ I k ∧ I.size j < sigmaQ I k := by
  simp [smallL, restL, and_comm]
theorem mem_mediumL (j : Fin N) :
    j ∈ mediumL I k ↔ I.size j < TQ I k ∧ sigmaQ I k ≤ I.size j := by
  simp [mediumL, restL, and_comm]

theorem listL_perm : (listL I k).Perm (List.finRange N) := by
  unfold listL
  rw [List.append_assoc]
  have h1 : (smallL I k ++ mediumL I k).Perm (restL I k) := by
    unfold smallL mediumL; exact List.filter_append_perm _ _
  have h2 : (largeL I k ++ restL I k).Perm (List.finRange N) := by
    unfold largeL restL; exact List.filter_append_perm _ _
  exact (List.Perm.append_left _ h1).trans h2

theorem listL_length : (listL I k).length = N := by
  rw [(listL_perm I k).length_eq, List.length_finRange]

theorem largeL_nodup : (largeL I k).Nodup := (List.nodup_finRange N).filter _
theorem smallL_nodup : (smallL I k).Nodup := ((List.nodup_finRange N).filter _).filter _
theorem mediumL_nodup : (mediumL I k).Nodup := ((List.nodup_finRange N).filter _).filter _

end

namespace H

theorem roundUp_val_succ (base p : ℚ) (f : ℕ) (x : ℚ) :
    (roundUp base p (f + 1) x).val =
      if x < p then (roundUp base p f (x * base)).val else x := by
  simp only [roundUp]
  by_cases h : x < p
  · simp [h, bind, qLt, qMul, qOp]
  · simp [h, bind, qLt, pure]

theorem roundUp_val_zero (base p : ℚ) (x : ℚ) : (roundUp base p 0 x).val = x := rfl

theorem roundUp_spec (base p : ℚ) : ∀ (f : ℕ) (x : ℚ), ∃ e ≤ f,
    (roundUp base p f x).val = x * base ^ e ∧ (∀ i < e, x * base ^ i < p) ∧
      (e < f → p ≤ x * base ^ e) := by
  intro f
  induction f with
  | zero => intro x; exact ⟨0, le_refl _, by simp [roundUp_val_zero], by simp, by simp⟩
  | succ f ih =>
    intro x
    rw [roundUp_val_succ]
    by_cases h : x < p
    · obtain ⟨e, he, h1, h2, h3⟩ := ih (x * base)
      refine ⟨e + 1, by omega, ?_, ?_, ?_⟩
      · rw [if_pos h, h1]; ring
      · intro i hi
        rcases i with _ | i
        · simpa using h
        · have := h2 i (by omega); rw [pow_succ]; linarith [show x * base * base ^ i = x * (base ^ i * base) by ring]
      · intro hlt; have := h3 (by omega); rw [pow_succ]; linarith [show x * base * base ^ e = x * (base ^ e * base) by ring]
    · refine ⟨0, by omega, by simp [h], by simp, fun _ => by simpa using h⟩

end H

namespace H
variable (I : Instance N m) (k : ℕ)

theorem TQ_eq : TQ I k = (N : ℚ) * Pq I * ((5 * k : ℕ) : ℚ) := by
  unfold TQ epsQ; rw [div_div_eq_mul_div]; ring
theorem sigmaQ_eq : sigmaQ I k = Pq I / (((5 * k : ℕ) : ℚ) * ((N : ℚ) * N)) := by
  unfold sigmaQ epsQ; field_simp
theorem baseQ_eq : baseQ k = 1 + 1 / ((5 * k : ℕ) : ℚ) := rfl

theorem T_eq_sigma (hN : 1 ≤ N) (hk : 1 ≤ k) :
    TQ I k = sigmaQ I k * ((N : ℚ) ^ 3 * ((5 * k : ℕ) : ℚ) ^ 2) := by
  rw [TQ_eq, sigmaQ_eq]
  have hN' : (N : ℚ) ≠ 0 := by have : (0:ℚ) < N := by exact_mod_cast hN
                               exact this.ne'
  have hK : ((5 * k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 5 * k ≠ 0)
  field_simp

theorem base_pow_ge (hk : 1 ≤ k) (n : ℕ) :
    1 + (n : ℚ) / ((5 * k : ℕ) : ℚ) ≤ baseQ k ^ n := by
  have hK : (0 : ℚ) < ((5 * k : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 5 * k)
  have h := one_add_mul_le_pow (a := 1 / ((5 * k : ℕ) : ℚ))
    (by have : 0 ≤ 1 / ((5 * k : ℕ) : ℚ) := by positivity
        linarith) n
  rw [baseQ_eq]
  have e : (n : ℚ) / ((5 * k : ℕ) : ℚ) = (n : ℚ) * (1 / ((5 * k : ℕ) : ℚ)) := by ring
  rw [e]; exact h

theorem base_gt_one (hk : 1 ≤ k) : 1 < baseQ k := by
  have hK : (0 : ℚ) < ((5 * k : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 5 * k)
  rw [baseQ_eq]; have : 0 < 1 / ((5 * k : ℕ) : ℚ) := by positivity
  linarith

theorem fuel_enough (hN : 1 ≤ N) (hk : 1 ≤ k) :
    TQ I k < sigmaQ I k * baseQ k ^ roundFuel (N := N) k := by
  have hs := sigmaQ_pos I k hN hk
  have hK : (0 : ℚ) < ((5 * k : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 5 * k)
  have hb := base_pow_ge k hk (roundFuel (N := N) k)
  rw [T_eq_sigma I k hN hk]
  apply mul_lt_mul_of_pos_left _ hs
  refine lt_of_lt_of_le ?_ hb
  have hf : ((roundFuel (N := N) k : ℕ) : ℚ) = (N : ℚ) ^ 3 * ((5 * k : ℕ) : ℚ) ^ 3 + 1 := by
    unfold roundFuel; push_cast; ring
  rw [hf]
  have : ((N : ℚ) ^ 3 * ((5 * k : ℕ) : ℚ) ^ 3 + 1) / ((5 * k : ℕ) : ℚ) =
      (N : ℚ) ^ 3 * ((5 * k : ℕ) : ℚ) ^ 2 + 1 / ((5 * k : ℕ) : ℚ) := by field_simp
  rw [this]
  have : 0 < 1 / ((5 * k : ℕ) : ℚ) := by positivity
  linarith

theorem rsz_spec (hN : 1 ≤ N) (hk : 1 ≤ k) (j : Fin N) (hj : j ∈ mediumL I k) :
    ∃ e ≤ roundFuel (N := N) k, rsz I k j = sigmaQ I k * baseQ k ^ e ∧
      (∀ i < e, sigmaQ I k * baseQ k ^ i < I.size j) ∧ I.size j ≤ rsz I k j := by
  obtain ⟨e, he, h1, h2, h3⟩ := roundUp_spec (baseQ k) (I.size j) (roundFuel (N := N) k)
    (sigmaQ I k)
  refine ⟨e, he, h1, h2, ?_⟩
  unfold rsz; rw [h1]
  rcases lt_or_eq_of_le he with hlt | heq
  · exact h3 hlt
  · subst heq
    have := fuel_enough I k hN hk
    have := ((mem_mediumL I k j).mp hj).1
    linarith

end H

section
variable (I : Instance N m) (k : ℕ)

theorem rsz_ge (hN : 1 ≤ N) (hk : 1 ≤ k) (j : Fin N) (hj : j ∈ mediumL I k) :
    I.size j ≤ rsz I k j := by
  obtain ⟨e, -, -, -, h⟩ := H.rsz_spec I k hN hk j hj; exact h

theorem rsz_lt (hN : 1 ≤ N) (hk : 1 ≤ k) (j : Fin N) (hj : j ∈ mediumL I k) :
    rsz I k j < baseQ k * I.size j := by
  obtain ⟨e, -, h1, h2, -⟩ := H.rsz_spec I k hN hk j hj
  have hb := H.base_gt_one k hk
  have hp := I.size_pos j
  rw [h1]
  rcases e with _ | e
  · have := ((mem_mediumL I k j).mp hj).2
    simp only [pow_zero, mul_one]; nlinarith
  · have := h2 e (by omega)
    rw [pow_succ, ← mul_assoc]; nlinarith

theorem rsz_form (hN : 1 ≤ N) (hk : 1 ≤ k) (j : Fin N) (hj : j ∈ mediumL I k) :
    ∃ e : ℕ, e ≤ 5 * k * (3 * Nat.log 2 N + 2 * Nat.log 2 (5 * k) + 6) ∧
      rsz I k j = sigmaQ I k * baseQ k ^ e := by
  obtain ⟨e, -, h1, h2, -⟩ := H.rsz_spec I k hN hk j hj
  refine ⟨e, ?_, h1⟩
  by_contra hcon
  push Not at hcon
  set J := 3 * Nat.log 2 N + 2 * Nat.log 2 (5 * k) + 5 with hJ
  have hlt := h2 (5 * k * J) (by nlinarith)
  have hT := ((mem_mediumL I k j).mp hj).1
  have hs := sigmaQ_pos I k hN hk
  rw [H.T_eq_sigma I k hN hk] at hT
  have hpow : baseQ k ^ (5 * k * J) < (N : ℚ) ^ 3 * ((5 * k : ℕ) : ℚ) ^ 2 := by
    have := lt_trans hlt hT
    exact lt_of_mul_lt_mul_left this hs.le

  have h2' : (2 : ℚ) ≤ baseQ k ^ (5 * k) := by
    have := H.base_pow_ge k hk (5 * k)
    have hK : ((5 * k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 5 * k ≠ 0)
    rw [div_self hK] at this; linarith
  have h3 : (2 : ℚ) ^ J ≤ baseQ k ^ (5 * k * J) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) h2' J
  have hN2 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hK2 : 5 * k < 2 ^ (Nat.log 2 (5 * k) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hnat : N ^ 3 * (5 * k) ^ 2 < 2 ^ J := by
    have e1 : N ^ 3 < (2 ^ (Nat.log 2 N + 1)) ^ 3 := Nat.pow_lt_pow_left hN2 (by norm_num)
    have e2 : (5 * k) ^ 2 < (2 ^ (Nat.log 2 (5 * k) + 1)) ^ 2 :=
      Nat.pow_lt_pow_left hK2 (by norm_num)
    have : (2 ^ (Nat.log 2 N + 1)) ^ 3 * (2 ^ (Nat.log 2 (5 * k) + 1)) ^ 2 = 2 ^ J := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
    rw [← this]; exact Nat.mul_lt_mul'' e1 e2
  have hnatQ : ((N : ℚ) ^ 3 * ((5 * k : ℕ) : ℚ) ^ 2) < (2 : ℚ) ^ J := by exact_mod_cast hnat
  linarith

theorem roundedInst_size_medium (hN : 1 ≤ N) (hk : 1 ≤ k) (j : Fin N) (hj : j ∈ mediumL I k) :
    (roundedInst I k).size j = rsz I k j := by
  simp only [roundedInst, if_pos hj]; exact max_eq_left (rsz_ge I k hN hk j hj)

theorem roundedInst_size_ge (j : Fin N) : I.size j ≤ (roundedInst I k).size j := by
  simp only [roundedInst]; split_ifs
  · exact le_max_right _ _
  · exact le_refl _

end

namespace H

theorem insertBy_val {α : Type} (le : α → α → Charged Bool) (x : α) :
    ∀ l : List α, (insertBy le x l).val = l.orderedInsert (fun a b => (le a b).val = true) x
  | [] => rfl
  | y :: ys => by
    simp only [insertBy, List.orderedInsert]
    by_cases h : (le x y).val = true
    · simp [bind, h, pure]
    · simp [bind, h, pure, insertBy_val le x ys]

theorem sortBy_val {α : Type} (le : α → α → Charged Bool) :
    ∀ l : List α, (sortBy le l).val = l.insertionSort (fun a b => (le a b).val = true)
  | [] => rfl
  | x :: xs => by
    simp only [sortBy, List.insertionSort]
    simp only [bind]
    rw [insertBy_val, sortBy_val le xs]
    rfl

def cle {N : ℕ} (a b : ℚ × ℚ × Fin N) : Prop := (classLe a b).val = true

instance cle_dec {N : ℕ} : DecidableRel (cle (N := N)) := fun a b =>
  instDecidableEqBool (classLe a b).val true

theorem cle_iff {N : ℕ} (a b : ℚ × ℚ × Fin N) : cle a b ↔
    (a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 ≤ b.2.2)))) := by
  simp [cle, classLe]

instance cle_total {N : ℕ} : Std.Total (cle (N := N)) := ⟨by
  intro a b
  rw [cle_iff, cle_iff]
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy a.2.1 b.2.1 with h' | h' | h'
    · exact Or.inl (Or.inr ⟨h, Or.inl h'⟩)
    · rcases le_total a.2.2 b.2.2 with h'' | h''
      · exact Or.inl (Or.inr ⟨h, Or.inr ⟨h', h''⟩⟩)
      · exact Or.inr (Or.inr ⟨h.symm, Or.inr ⟨h'.symm, h''⟩⟩)
    · exact Or.inr (Or.inr ⟨h.symm, Or.inl h'⟩)
  · exact Or.inr (Or.inl h)⟩

instance cle_trans {N : ℕ} : IsTrans _ (cle (N := N)) := ⟨by
  intro a b c hab hbc
  rw [cle_iff] at *
  rcases hab with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩ <;> rcases hbc with g1 | ⟨g1, g2 | ⟨g2, g3⟩⟩
  all_goals first
    | exact Or.inl (by linarith)
    | exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
    | exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, le_trans h3 g3⟩⟩⟩

theorem sortBy_classLe_perm {N : ℕ} (l : List (ℚ × ℚ × Fin N)) :
    (sortBy classLe l).val.Perm l := by
  rw [sortBy_val]; exact List.perm_insertionSort _ _

theorem sortBy_classLe_pairwise {N : ℕ} (l : List (ℚ × ℚ × Fin N)) :
    (sortBy classLe l).val.Pairwise cle := by
  rw [sortBy_val]; exact List.pairwise_insertionSort cle l

theorem groupClasses_sub {N : ℕ} : ∀ (l : List (ℚ × ℚ × Fin N)), ∀ cl ∈ groupClasses l,
    ∃ s : List (ℚ × ℚ × Fin N), s.Sublist l ∧ s ≠ [] ∧ cl.jobs = s.map (fun x => x.2.2) ∧
      ∀ x ∈ s, x.1 = cl.size
  | [] => by simp [groupClasses]
  | x :: xs => by
    intro cl hcl
    have ih := groupClasses_sub xs
    unfold groupClasses at hcl
    rcases hg : groupClasses xs with _ | ⟨c, cs⟩
    · rw [hg] at hcl
      simp only [List.mem_singleton] at hcl; subst hcl
      exact ⟨[x], by simp, by simp, by simp, by simp⟩
    · rw [hg] at hcl
      dsimp only at hcl
      by_cases hs : c.size = x.1
      · rw [if_pos hs] at hcl
        simp only [List.mem_cons] at hcl
        rcases hcl with rfl | hcl
        · obtain ⟨s, hs1, hs2, hs3, hs4⟩ := ih c (by rw [hg]; simp)
          refine ⟨x :: s, hs1.cons_cons _, by simp, by simp [hs3], ?_⟩
          intro y hy; simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact hs.symm
          · exact hs4 y hy
        · obtain ⟨s, hs1, hs2, hs3, hs4⟩ := ih cl (by rw [hg]; simp [hcl])
          exact ⟨s, hs1.cons _, hs2, hs3, hs4⟩
      · rw [if_neg hs] at hcl
        simp only [List.mem_cons] at hcl
        rcases hcl with rfl | hc | hcl
        · exact ⟨[x], by simp, by simp, by simp, by simp⟩
        · rw [hc]
          obtain ⟨s, hs1, hs2, hs3, hs4⟩ := ih c (by rw [hg]; simp)
          exact ⟨s, hs1.cons _, hs2, hs3, hs4⟩
        · obtain ⟨s, hs1, hs2, hs3, hs4⟩ := ih cl (by rw [hg]; simp [hcl])
          exact ⟨s, hs1.cons _, hs2, hs3, hs4⟩

theorem groupClasses_flatMap {N : ℕ} : ∀ (l : List (ℚ × ℚ × Fin N)),
    (groupClasses l).flatMap DPClass.jobs = l.map (fun x => x.2.2)
  | [] => by simp [groupClasses]
  | x :: xs => by
    have ih := groupClasses_flatMap xs
    unfold groupClasses
    rcases hg : groupClasses xs with _ | ⟨c, cs⟩
    · rw [hg] at ih; simp at ih; simp [ih]
    · rw [hg] at ih
      dsimp only
      by_cases hs : c.size = x.1
      · rw [if_pos hs]; simp only [List.flatMap_cons, List.map_cons] at ih ⊢
        rw [← ih]; simp
      · rw [if_neg hs]; simp only [List.flatMap_cons, List.map_cons] at ih ⊢
        rw [← ih]; simp

theorem groupClasses_sizes {N : ℕ} : ∀ (l : List (ℚ × ℚ × Fin N)),
    l.Pairwise (fun a b => a.1 ≤ b.1) →
    ((groupClasses l).map DPClass.size).Pairwise (· < ·) ∧
      ∀ cl ∈ groupClasses l, ∃ y ∈ l, y.1 = cl.size
  | [] => by simp [groupClasses]
  | x :: xs => by
    intro hp
    rw [List.pairwise_cons] at hp
    obtain ⟨ih1, ih2⟩ := groupClasses_sizes xs hp.2
    unfold groupClasses
    rcases hg : groupClasses xs with _ | ⟨c, cs⟩
    · simp
    · rw [hg] at ih1 ih2
      obtain ⟨yc, hyc, hyc'⟩ := ih2 c (by simp)
      have hxc : x.1 ≤ c.size := hyc' ▸ hp.1 yc hyc
      dsimp only
      by_cases hs : c.size = x.1
      · rw [if_pos hs]
        refine ⟨by simpa using ih1, ?_⟩
        intro cl hcl; simp only [List.mem_cons] at hcl
        rcases hcl with rfl | hcl
        · exact ⟨x, by simp, hs.symm⟩
        · obtain ⟨y, hy, hy'⟩ := ih2 cl (by simp [hcl]); exact ⟨y, by simp [hy], hy'⟩
      · rw [if_neg hs]
        refine ⟨?_, ?_⟩
        · simp only [List.map_cons, List.pairwise_cons] at ih1 ⊢
          have hlt : x.1 < c.size := lt_of_le_of_ne hxc (Ne.symm hs)
          refine ⟨?_, ih1⟩
          intro a ha
          simp only [List.mem_cons] at ha
          rcases ha with rfl | ha
          · exact hlt
          · exact lt_trans hlt (ih1.1 a ha)
        · intro cl hcl; simp only [List.mem_cons] at hcl
          rcases hcl with rfl | hc | hcl
          · exact ⟨x, by simp, rfl⟩
          · rw [hc]; exact ⟨yc, by simp [hyc], hyc'⟩
          · obtain ⟨y, hy, hy'⟩ := ih2 cl (by simp [hcl]); exact ⟨y, by simp [hy], hy'⟩

end H

namespace H
variable (I : Instance N m) (k : ℕ)

def triplesL : List (ℚ × ℚ × Fin N) := (sizedL I k).map fun x => (x.1, I.probability x.2, x.2)
def sortedL : List (ℚ × ℚ × Fin N) := (sortBy classLe (triplesL I k)).val

theorem classesL_eq : classesL I k = groupClasses (sortedL I k) := rfl

theorem sortedL_perm : (sortedL I k).Perm (triplesL I k) := sortBy_classLe_perm _

theorem triplesL_map : (triplesL I k).map (fun x => x.2.2) = mediumL I k := by
  simp [triplesL, sizedL, List.map_map, Function.comp_def]

theorem mem_triplesL (x : ℚ × ℚ × Fin N) :
    x ∈ triplesL I k ↔ ∃ j ∈ mediumL I k, x = (rsz I k j, I.probability j, j) := by
  simp only [triplesL, sizedL, List.map_map, List.mem_map, Function.comp_def]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

theorem mem_sortedL (x : ℚ × ℚ × Fin N) (hx : x ∈ sortedL I k) :
    ∃ j ∈ mediumL I k, x = (rsz I k j, I.probability j, j) :=
  (mem_triplesL I k x).mp ((sortedL_perm I k).subset hx)

theorem flatMap_eq : (classesL I k).flatMap DPClass.jobs = (sortedL I k).map (fun x => x.2.2) :=
  groupClasses_flatMap _

theorem flatMap_perm : ((classesL I k).flatMap DPClass.jobs).Perm (mediumL I k) := by
  rw [flatMap_eq, ← triplesL_map]; exact (sortedL_perm I k).map _

theorem sortedL_map_nodup : ((sortedL I k).map fun x => x.2.2).Nodup := by
  rw [← flatMap_eq]; exact (flatMap_perm I k).nodup_iff.mpr (mediumL_nodup I k)

theorem jobsOf_aux : ∀ l : List (DPClass N),
    (l.zip (l.map fun c => c.jobs.length)).flatMap
      (fun x => x.1.jobs.drop (x.1.jobs.length - x.2)) = l.flatMap DPClass.jobs
  | [] => rfl
  | c :: cs => by simp [jobsOf_aux cs]

end H

section
variable (I : Instance N m) (k : ℕ)

theorem classes_jobs_perm : ((classesL I k).flatMap DPClass.jobs).Perm (mediumL I k) :=
  H.flatMap_perm I k

theorem classes_ok (hN : 1 ≤ N) (hk : 1 ≤ k) : ClassesOK (roundedInst I k) (classesL I k) where
  nodup := (H.flatMap_perm I k).nodup_iff.mpr (mediumL_nodup I k)
  size_eq := by
    intro cl hcl j hj
    obtain ⟨s, hs1, -, hs3, hs4⟩ := H.groupClasses_sub _ cl hcl
    rw [hs3, List.mem_map] at hj
    obtain ⟨x, hx, rfl⟩ := hj
    obtain ⟨j, hjm, rfl⟩ := H.mem_sortedL I k x (hs1.subset hx)
    rw [← hs4 _ hx, roundedInst_size_medium I k hN hk j hjm]
  sizes_nodup := by
    have hp : (H.sortedL I k).Pairwise (fun a b => a.1 ≤ b.1) :=
      (H.sortBy_classLe_pairwise _).imp (fun {a b} h => by
        rw [H.cle_iff] at h
        rcases h with h | ⟨h, -⟩
        · exact h.le
        · exact h.le)
    exact (H.groupClasses_sizes _ hp).1.imp (fun h => ne_of_lt h)
  sorted := by
    intro cl hcl
    obtain ⟨s, hs1, -, hs3, hs4⟩ := H.groupClasses_sub _ cl hcl
    rw [hs3, List.pairwise_map]
    have h1 : s.Pairwise H.cle := (H.sortBy_classLe_pairwise _).sublist hs1
    have h2 : s.Pairwise (fun a b => a.2.2 ≠ b.2.2) := by
      have := (H.sortedL_map_nodup I k).sublist (hs1.map _)
      rwa [List.Nodup, List.pairwise_map] at this
    refine (h1.and h2).imp_of_mem ?_
    intro a b ha hb ⟨hab, hne⟩
    obtain ⟨ja, -, rfl⟩ := H.mem_sortedL I k a (hs1.subset ha)
    obtain ⟨jb, -, rfl⟩ := H.mem_sortedL I k b (hs1.subset hb)
    have hsa := hs4 _ ha; have hsb := hs4 _ hb
    simp only at hsa hsb hne
    rw [H.cle_iff] at hab
    simp only [roundedInst] at hab ⊢
    rcases hab with h | ⟨-, h | ⟨h, h'⟩⟩
    · exfalso; rw [hsa, hsb] at h; exact lt_irrefl _ h
    · exact Or.inl h
    · exact Or.inr ⟨h, lt_of_le_of_ne h' (fun e => hne (Fin.ext e))⟩
  nonempty := by
    intro cl hcl
    obtain ⟨s, -, hs2, hs3, -⟩ := H.groupClasses_sub _ cl hcl
    rw [hs3]; simpa using hs2

theorem counts0_ok : CountsOK (classesL I k) (counts0 I k) := by
  refine ⟨by simp [counts0], ?_⟩
  intro i h₁ h₂
  simp [counts0]

theorem counts0_sum : (counts0 I k).sum = (mediumL I k).length := by
  rw [← (H.flatMap_perm I k).length_eq, List.length_flatMap]; rfl

theorem sizedL_length : (sizedL I k).length = (counts0 I k).sum := by
  rw [counts0_sum]; simp [sizedL]

theorem jobsOf_counts0 : jobsOf (classesL I k) (counts0 I k) = (mediumL I k).toFinset := by
  unfold jobsOf counts0
  rw [H.jobsOf_aux]
  exact List.toFinset_eq_of_perm _ _ (H.flatMap_perm I k)

theorem classes_size_mem (cl : DPClass N) (hcl : cl ∈ classesL I k) :
    ∃ j ∈ mediumL I k, cl.size = rsz I k j := by
  obtain ⟨s, hs1, hs2, -, hs4⟩ := H.groupClasses_sub _ cl hcl
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil s hs2
  obtain ⟨j, hj, rfl⟩ := H.mem_sortedL I k x (hs1.subset hx)
  exact ⟨j, hj, (hs4 _ hx).symm⟩

theorem septOrder_perm : (septOrder I).Perm (List.finRange N) := by
  unfold septOrder
  have := (H.sortBy_classLe_perm ((List.finRange N).map fun j =>
    (I.probability j * I.size j, (0 : ℚ), j))).map (fun x => x.2.2)
  simpa [List.map_map, Function.comp_def] using this

theorem septOrder_sorted : (septOrder I).Pairwise (fun i j => mu I i ≤ mu I j) := by
  unfold septOrder
  rw [List.pairwise_map]
  refine (H.sortBy_classLe_pairwise _).imp_of_mem ?_
  intro a b ha hb hab
  have ha' := (H.sortBy_classLe_perm _).subset ha
  have hb' := (H.sortBy_classLe_perm _).subset hb
  simp only [List.mem_map, List.mem_finRange, true_and] at ha' hb'
  obtain ⟨i, rfl⟩ := ha'
  obtain ⟨j, rfl⟩ := hb'
  rw [H.cle_iff] at hab
  have : I.probability i * I.size i ≤ I.probability j * I.size j := by
    rcases hab with h | ⟨h, -⟩
    · exact h.le
    · exact h.le
  simp only [mu, pr, sz]
  exact_mod_cast this

end

end QP
end BernoulliQPTAS.Scheduling

end


