-- Prove2me | solution 1 for PopularMixed.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T05:14:31.645529+00:00
-- url     : https://prove2.me/submissions/9828d807-80e0-49d5-982c-86e08f99b282

import Mathlib
import Definitions.hex_27.hex_b5.Def_PopularMixed_Model
import Definitions.hex_d4.hex_09.Def_PopularMixed_Fractional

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

private theorem allTight {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (x : A → B → ℝ) (α : A ⊕ B → ℝ) (hxα : G.InP'G x α)
    : (∀ a b, 0 < x a b → α (.inl a) + α (.inr b) = G.wt x a b) ∧
      (∀ i, lrA x i * (α (.inl i) + G.voteA x i none) = 0) ∧
      (∀ j, lrB x j * (α (.inr j) + G.voteB x j none) = 0) := by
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
  let la i := lrA x i * (α (.inl i) + G.voteA x i none)
  let lb j := lrB x j * (α (.inr j) + G.voteB x j none)
  have nla i : 0 ≤ la i := mul_nonneg (sub_nonneg.mpr (hA i)) (by linarith [ha i])
  have nlb j : 0 ≤ lb j := mul_nonneg (sub_nonneg.mpr (hB j)) (by linarith [hb j])
  have total : (∑ i, ∑ j, slack i j) + (∑ i, la i) + (∑ j, lb j) = 0 := by
    have splitS i j : slack i j = x i j * (α (.inl i) + G.voteA x i (some j)) +
        x i j * (α (.inr j) + G.voteB x j (some i)) := by simp [slack, Instance.wt]; ring
    simp_rw [splitS, Finset.sum_add_distrib, ra]
    rw [Finset.sum_comm (f := fun i j => x i j * (α (.inr j) + G.voteB x j (some i)))]
    simp_rw [rb, Finset.sum_sub_distrib]
    rw [Fintype.sum_sum_type] at hz
    dsimp only [la,lb]
    linarith only [hz]
  have zs : ∑ i, ∑ j, slack i j = 0 := by
    have := Finset.sum_nonneg (s := Finset.univ) (fun i _ => nla i)
    have := Finset.sum_nonneg (s := Finset.univ) (fun j _ => nlb j)
    have := Finset.sum_nonneg (s := Finset.univ) (fun i _ => Finset.sum_nonneg (s := Finset.univ) (fun j _ => hs i j))
    linarith
  have za : ∑ i, la i = 0 := by
    have := Finset.sum_nonneg (s := Finset.univ) (fun i _ => nla i)
    have := Finset.sum_nonneg (s := Finset.univ) (fun j _ => nlb j)
    linarith
  have zb : ∑ j, lb j = 0 := by linarith
  refine ⟨?_,fun i => ?_, fun j => ?_⟩
  · intro a b hp
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg (s := Finset.univ) (fun j _ => hs i j))).mp zs a (Finset.mem_univ _)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hs a j)).mp hi b (Finset.mem_univ _)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left hp.ne')
  · exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nla i)).mp za i (Finset.mem_univ _)
  · exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nlb j)).mp zb j (Finset.mem_univ _)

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

private theorem voteFacts {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ) (r : I → ℕ)
    (ok : I → Prop) [DecidablePred ok] (off : ∀ j, ¬ok j → x j = 0) (hn : ∀ j, 0 ≤ x j)
    (strict : ∀ j i, ok j → ok i → r j = r i → j = i) (vote : I → ℝ)
    (hv : ∀ i, vote i = (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r j < r i), x j) -
      (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r i < r j), x j) - (1 - ∑ j, x j)) :
    (∀ i, 0 < x i → x i - 1 ≤ vote i) ∧
    ((∑ j, x j) = 1 → ∃ i, 0 < x i ∧ vote i = 1 - x i) := by
  classical
  have ho i (hi : 0 < x i) : ok i := by by_contra h; exact hi.ne' (off i h)
  constructor
  · intro i hi
    have parts := rowParts x r ok off i (fun j hj => strict j i hj (ho i hi))
    have nb := Finset.sum_nonneg (s := Finset.univ.filter (fun j => ok j ∧ r j < r i)) (fun j _ => hn j)
    rw [hv]; linarith only [parts,nb]
  · intro full
    let s := Finset.univ.filter (fun j => 0 < x j)
    have hs : s.Nonempty := by
      by_contra empty
      have hz (j : I) : x j = 0 := le_antisymm (le_of_not_gt (fun hj => empty ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩)) (hn j)
      simp [hz] at full
    obtain ⟨i,hi,hmax⟩ := s.exists_max_image r hs
    have pos := (Finset.mem_filter.mp hi).2
    refine ⟨i,pos,?_⟩
    have parts := rowParts x r ok off i (fun j hj => strict j i hj (ho i pos))
    have worst : (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r i < r j), x j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact le_antisymm (le_of_not_gt (fun h => ((Finset.mem_filter.mp hj).2.2).not_ge
        (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))) (hn j)
    rw [hv]; linarith only [parts,worst,full]

private theorem boundVertex {I : Type*} [Fintype I] (x v w γ : I → ℝ) (z : ℝ)
    (nm : 0 ≤ ∑ j, x j)
    (last : (1 - ∑ j, x j) * (z + ∑ j, x j) = 0)
    (worst : (∑ j, x j) = 1 → ∃ i, 0 < x i ∧ v i = 1 - x i)
    (lo : ∀ i, 0 < x i → x i - 1 ≤ w i) (partner : ∀ i, -1 ≤ γ i)
    (tight : ∀ i, 0 < x i → z + γ i = -v i - w i) : z ≤ 1 := by
  by_cases full : (∑ j, x j) = 1
  · obtain ⟨i,hi,hv⟩ := worst full
    linarith only [tight i hi, hv, lo i hi, partner i]
  · have := (mul_eq_zero.mp last).resolve_left (sub_ne_zero.mpr (Ne.symm full))
    linarith

private theorem upperWitness {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (G : Instance A B)
    (x : A → B → ℝ) (α : A ⊕ B → ℝ) (hxα : G.InP'G x α) :
    ∀ u, α u ≤ 1 := by
  classical
  obtain ⟨tight,lastA,lastB⟩ := allTight G x α hxα
  obtain ⟨⟨hn,off,hA,hB⟩,_,_,ca,cb⟩ := hxα
  have factsA a := voteFacts (x a) (G.rankA a) (fun b => (a,b) ∈ G.E) (off a) (hn a)
    (G.rankA_inj a) (fun b => G.voteA x a (some b)) (fun _ => rfl)
  have factsB b := voteFacts (fun a => x a b) (G.rankB b) (fun a => (a,b) ∈ G.E)
    (fun a => off a b) (fun a => hn a b) (G.rankB_inj b) (fun a => G.voteB x b (some a)) (fun _ => rfl)
  have na a : G.voteA x a none = ∑ j, x a j := onlyOk _ _ (off a)
  have nb b : G.voteB x b none = ∑ i, x i b := onlyOk _ _ (fun i => off i b)
  rintro (a|b)
  · apply boundVertex (x a) (fun b => G.voteA x a (some b)) (fun b => G.voteB x b (some a))
      (fun b => α (.inr b)) _ (Finset.sum_nonneg (fun j _ => hn a j))
      (by simpa only [lrA,na] using lastA a) (factsA a).2 (fun b => (factsB b).1 a)
    · intro b; have := cb b; rw [nb] at this; linarith [hB b]
    · intro b hp; exact tight a b hp
  · apply boundVertex (fun a => x a b) (fun a => G.voteB x b (some a)) (fun a => G.voteA x a (some b))
      (fun a => α (.inl a)) _ (Finset.sum_nonneg (fun i _ => hn i b))
      (by simpa only [lrB,nb] using lastB b) (factsB b).2 (fun a => (factsA a).1 b)
    · intro a; have := ca a; rw [na] at this; linarith [hA a]
    · intro a hp; have ht := tight a b hp; unfold Instance.wt at ht; linarith

theorem solution {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (G : Instance A B)
    (_hG : G.HasPerfectStableMatching) (x : A → B → ℝ) (α : A ⊕ B → ℝ) (hxα : G.InP'G x α) :
    ∀ u, α u ≤ 1 := upperWitness G x α hxα
