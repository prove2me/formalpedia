-- Prove2me | solution 1 for PopularMixed.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T05:11:34.082417+00:00
-- url     : https://prove2.me/submissions/d1be2cc1-4a21-46f6-a234-60e2e50abf7b

import Mathlib
import Definitions.hex_27.hex_b5.Def_PopularMixed_Model
import Definitions.hex_d4.hex_09.Def_PopularMixed_Fractional
import Definitions.hex_21.hex_0a.Def_PopularMixed_Arrays

open PopularMixed

private theorem eraseGuard {I : Type*} [Fintype I] (x : I → ℝ) (ok cmp : I → Prop)
    [DecidablePred ok] [DecidablePred cmp] (off : ∀ j, ¬ok j → x j = 0) :
    (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ cmp j), x j) =
      ∑ j, if cmp j then x j else 0 := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases ho : ok j <;> simp [ho, off]

private theorem onlyOk {I : Type*} [Fintype I] (x : I → ℝ) (ok : I → Prop)
    [DecidablePred ok] (off : ∀ j, ¬ok j → x j = 0) :
    (∑ j ∈ Finset.univ.filter ok, x j) = ∑ j, x j := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl (fun j _ => by by_cases h : ok j <;> simp [h, off])

private theorem rowBalance {I : Type*} [Fintype I] (x : I → ℝ) (rank : I → ℕ)
    (ok : I → Prop) [DecidablePred ok] (off : ∀ j, ¬ok j → x j = 0) :
    (∑ i, x i * ((∑ j ∈ Finset.univ.filter (fun j => ok j ∧ rank j < rank i), x j) -
      (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ rank i < rank j), x j) - (1 - ∑ j, x j))) +
      (1 - ∑ j, x j) * (∑ j ∈ Finset.univ.filter ok, x j) = 0 := by
  simp_rw [eraseGuard x ok _ off, onlyOk x ok off, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul]
  have h : (∑ i, x i * ∑ j, if rank j < rank i then x j else 0) =
      ∑ i, x i * ∑ j, if rank i < rank j then x j else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : rank j < rank i <;> simp [h, mul_comm]
  rw [h, sub_self, zero_sub]
  rw [← Finset.sum_mul]; ring

private theorem edgeTight {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (x : A → B → ℝ) (α : A ⊕ B → ℝ) (hxα : G.InP'G x α)
    (a : A) (b : B) (_hab : (a,b) ∈ G.E) (hp : 0 < x a b) :
    α (.inl a) + α (.inr b) = G.wt x a b := by
  classical
  obtain ⟨⟨hx,off,hA,hB⟩,hz,he,ha,hb⟩ := hxα
  let slack := fun i j => x i j * (α (.inl i) + α (.inr j) - G.wt x i j)
  have hs i j : 0 ≤ slack i j := by
    by_cases h : (i,j) ∈ G.E
    · exact mul_nonneg (hx ..) (sub_nonneg.mpr (he _ _ h))
    · simp [slack, off i j h]
  have ra i : (∑ j, x i j * (α (.inl i) + G.voteA x i (some j))) =
      α (.inl i) - lrA x i * (α (.inl i) + G.voteA x i none) := by
    have h := rowBalance (x i) (G.rankA i) (fun j => (i,j) ∈ G.E) (off i)
    change (∑ j, x i j * G.voteA x i (some j)) + lrA x i * G.voteA x i none = 0 at h
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    unfold lrA at *; linarith only [h]
  have rb j : (∑ i, x i j * (α (.inr j) + G.voteB x j (some i))) =
      α (.inr j) - lrB x j * (α (.inr j) + G.voteB x j none) := by
    have h := rowBalance (fun i => x i j) (G.rankB j) (fun i => (i,j) ∈ G.E) (fun i => off i j)
    change (∑ i, x i j * G.voteB x j (some i)) + lrB x j * G.voteB x j none = 0 at h
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    unfold lrB at *; linarith only [h]
  have total : ∑ i, ∑ j, slack i j ≤ 0 := by
    have splitS i j : slack i j = x i j * (α (.inl i) + G.voteA x i (some j)) +
        x i j * (α (.inr j) + G.voteB x j (some i)) := by simp [slack, Instance.wt]; ring
    simp_rw [splitS, Finset.sum_add_distrib, ra]
    rw [Finset.sum_comm (f := fun i j => x i j * (α (.inr j) + G.voteB x j (some i)))]
    simp_rw [rb, Finset.sum_sub_distrib]
    rw [Fintype.sum_sum_type] at hz
    have hla : 0 ≤ ∑ i, lrA x i * (α (.inl i) + G.voteA x i none) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (sub_nonneg.mpr (hA i)) (by linarith [ha i]))
    have hlb : 0 ≤ ∑ j, lrB x j * (α (.inr j) + G.voteB x j none) :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (sub_nonneg.mpr (hB j)) (by linarith [hb j]))
    linarith
  have h₁ := Finset.single_le_sum (s := Finset.univ) (f := slack a) (fun j _ => hs a j) (Finset.mem_univ b)
  have h₂ := Finset.single_le_sum (s := Finset.univ) (f := fun i => ∑ j, slack i j)
    (fun i _ => Finset.sum_nonneg (fun j _ => hs i j)) (Finset.mem_univ a)
  have hzero : slack a b = 0 := le_antisymm (h₁.trans (h₂.trans total)) (hs a b)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hp.ne')

private theorem rowParts {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ) (r : I → ℕ)
    (ok : I → Prop) [DecidablePred ok] (off : ∀ j, ¬ok j → x j = 0)
    (i : I) (uniq : ∀ j, ok j → r j = r i → j = i) :
    (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r j < r i), x j) +
    (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r i < r j), x j) + x i = ∑ j, x j := by
  simp_rw [eraseGuard x ok _ off]
  have hx : x i = ∑ j, if i = j then x j else 0 := by simp
  rw [hx, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : i = j
  · simp [he]
  · rcases lt_trichotomy (r i) (r j) with h | h | h
    · simp [he,h,h.not_gt]
    · have ho : ¬ok j := fun hj => he (uniq j hj h.symm).symm
      simp [he,off j ho]
    · simp [he,h,h.not_gt]

theorem solution {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (G : Instance A B)
    (x : A → B → ℝ) (α : A ⊕ B → ℝ) (hxα : G.InP'G x α) (a : A) (b : B) (hab : (a, b) ∈ G.E) :
    x a b + G.belowA x a b + G.belowB x b a ≤ rA α a + (1 - rB α b) ∧
      (0 < x a b → x a b + G.belowA x a b + G.belowB x b a = rA α a + (1 - rB α b)) := by
  have ha := rowParts (x a) (G.rankA a) (fun j => (a,j) ∈ G.E) (hxα.1.2.1 a) b
    (fun j hj he => G.rankA_inj a j b hj hab he)
  have hb := rowParts (fun i => x i b) (G.rankB b) (fun i => (i,b) ∈ G.E)
    (fun i => hxα.1.2.1 i b) a (fun i hi he => G.rankB_inj b i a hi hab he)
  have formula : G.wt x a b = 2*(x a b + G.belowA x a b + G.belowB x b a) - 2 := by
    unfold Instance.wt Instance.voteA Instance.voteB Instance.belowA Instance.belowB lrA lrB
    linarith only [ha,hb]
  have bound := hxα.2.2.1 a b hab
  unfold rA rB
  constructor
  · linarith
  · intro hp
    have ht := edgeTight G x α hxα a b hab hp
    linarith
