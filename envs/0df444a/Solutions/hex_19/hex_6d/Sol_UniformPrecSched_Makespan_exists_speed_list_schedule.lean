-- Prove2me | solution 1 for UniformPrecSched.Makespan.exists_speed_list_schedule
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T22:52:52.222024+00:00
-- url     : https://prove2.me/submissions/430843b9-9ccd-4d97-a396-d1af3c5a4fdd

import Mathlib
import Definitions.hex_90.hex_0e.Def_UniformPrecSched_Makespan_Model
set_option autoImplicit false
open Classical

namespace UniformPrecSched.Makespan
variable {n m : ℕ}

noncomputable def Cf (I : Instance n m) (μ : Fin n → Fin m) (S : Fin n → ℝ) (j : Fin n) : ℝ :=
  S j + I.p j / I.s (μ j)

noncomputable def Ev (I : Instance n m) (A : Finset (Fin n)) (μ : Fin n → Fin m) (S : Fin n → ℝ)
    (j : Fin n) (i : Fin m) : ℝ :=
  (insert (0:ℝ) ((A.filter fun j' => μ j' = i ∨ I.prec j' j).image (Cf I μ S))).sup'
    (Finset.insert_nonempty _ _) id

lemma Ev_nonneg (I : Instance n m) (A : Finset (Fin n)) (μ : Fin n → Fin m) (S : Fin n → ℝ)
    (j : Fin n) (i : Fin m) : 0 ≤ Ev I A μ S j i := by
  unfold Ev
  exact Finset.le_sup' (f := id) (Finset.mem_insert_self _ _)

lemma le_Ev (I : Instance n m) (A : Finset (Fin n)) (μ : Fin n → Fin m) (S : Fin n → ℝ)
    (j : Fin n) (i : Fin m) (j' : Fin n) (hj : j' ∈ A) (hc : μ j' = i ∨ I.prec j' j) :
    Cf I μ S j' ≤ Ev I A μ S j i := by
  unfold Ev
  have hm : j' ∈ A.filter (fun j' => μ j' = i ∨ I.prec j' j) := Finset.mem_filter.2 ⟨hj, hc⟩
  exact Finset.le_sup' (f := id)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (Cf I μ S) hm))

lemma Ev_le (I : Instance n m) (A : Finset (Fin n)) (μ : Fin n → Fin m) (S : Fin n → ℝ)
    (j : Fin n) (i : Fin m) (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ j' ∈ A, (μ j' = i ∨ I.prec j' j) → Cf I μ S j' ≤ t) : Ev I A μ S j i ≤ t := by
  unfold Ev
  apply Finset.sup'_le
  intro b hb
  rcases Finset.mem_insert.1 hb with rfl | hb
  · simpa using ht
  · obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨hjA, hc⟩ := Finset.mem_filter.1 hj'
    exact h j' hjA hc

lemma exists_of_lt_Ev (I : Instance n m) (A : Finset (Fin n)) (μ : Fin n → Fin m) (S : Fin n → ℝ)
    (j : Fin n) (i : Fin m) (t : ℝ) (ht : 0 ≤ t) (hlt : t < Ev I A μ S j i) :
    ∃ j' ∈ A, (μ j' = i ∨ I.prec j' j) ∧ t < Cf I μ S j' := by
  by_contra hcon
  push_neg at hcon
  have := Ev_le I A μ S j i t ht (fun j' hj hc => hcon j' hj hc)
  linarith

structure Inv (I : Instance n m) (k : Assignment I) (A : Finset (Fin n)) (μ : Fin n → Fin m)
    (S : Fin n → ℝ) : Prop where
  v1 : ∀ j ∈ A, I.s (μ j) = classSpeed I (k j)
  v2 : ∀ j ∈ A, 0 ≤ S j
  v3 : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → μ i = μ j → Cf I μ S i ≤ S j ∨ Cf I μ S j ≤ S i
  v4 : ∀ j ∈ A, ∀ i, I.prec i j → i ∈ A ∧ Cf I μ S i ≤ S j
  ni : ∀ j ∈ A, ∀ (t : ℝ) (i : Fin m), 0 ≤ t → I.s i = classSpeed I (k j) →
    (∀ j', I.prec j' j → Cf I μ S j' ≤ t) → t < S j →
    ∃ j' ∈ A, μ j' = i ∧ S j' ≤ t ∧ t < Cf I μ S j'
  pp : ∀ j, j ∉ A → (∀ j', I.prec j' j → j' ∈ A) → ∀ (t : ℝ) (i : Fin m), 0 ≤ t →
    I.s i = classSpeed I (k j) →
    (∀ j', I.prec j' j → Cf I μ S j' ≤ t) → (∃ j' ∈ A, μ j' = i ∧ t < Cf I μ S j') →
    ∃ j' ∈ A, μ j' = i ∧ S j' ≤ t ∧ t < Cf I μ S j'
  rr : ∀ (t : ℝ) (i : Fin m), (∀ j' ∈ A, S j' ≤ t) →
    (∃ j' ∈ A, μ j' = i ∧ t < Cf I μ S j') →
    ∃ j' ∈ A, μ j' = i ∧ S j' ≤ t ∧ t < Cf I μ S j'
  hh : ∀ j' ∈ A, ∀ j, j ∉ A → (∀ j'', I.prec j'' j → j'' ∈ A) → ∀ i,
    I.s i = classSpeed I (k j) → S j' ≤ Ev I A μ S j i

lemma exists_machine (I : Instance n m) (κ : Fin (numSpeeds I)) : ∃ i, I.s i = classSpeed I κ := by
  have h : classSpeed I κ ∈ speedSet I := Finset.orderEmbOfFin_mem _ _ _
  obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h
  exact ⟨i, hi⟩

lemma step (I : Instance n m) (k : Assignment I) (A : Finset (Fin n)) (μ : Fin n → Fin m)
    (S : Fin n → ℝ) (h : Inv I k A μ S) (hne : A ≠ Finset.univ) :
    ∃ p, p ∉ A ∧ ∃ (μ' : Fin n → Fin m) (S' : Fin n → ℝ), (∀ j ∈ A, μ' j = μ j ∧ S' j = S j) ∧
      Inv I k (insert p A) μ' S' := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ A := by
    by_contra hc
    push_neg at hc
    exact hne (Finset.eq_univ_iff_forall.2 hc)
  have wf : WellFounded I.prec := by
    haveI : IsTrans (Fin n) I.prec := ⟨I.prec_trans⟩
    haveI : IsIrrefl (Fin n) I.prec := ⟨I.prec_irrefl⟩
    exact Finite.wellFounded_of_trans_of_irrefl I.prec
  obtain ⟨j0, hj0, hmin0⟩ := wf.has_min {j | j ∉ A} ⟨x, hx⟩
  have hav0 : ∀ j', I.prec j' j0 → j' ∈ A := by
    intro j' hj'
    by_contra hc
    exact hmin0 j' hc hj'
  obtain ⟨i1, hi1⟩ := exists_machine I (k j0)
  let P : Finset (Fin n × Fin m) := (Finset.univ : Finset (Fin n × Fin m)).filter fun q =>
    q.1 ∉ A ∧ (∀ j', I.prec j' q.1 → j' ∈ A) ∧ I.s q.2 = classSpeed I (k q.1)
  have hPne : P.Nonempty := ⟨(j0, i1), Finset.mem_filter.2 ⟨Finset.mem_univ _, hj0, hav0, hi1⟩⟩
  obtain ⟨⟨p, i0⟩, hq, hmin⟩ := Finset.exists_min_image P (fun q => Ev I A μ S q.1 q.2) hPne
  have hq' := (Finset.mem_filter.1 hq).2
  have hpA : p ∉ A := hq'.1
  have hav : ∀ j', I.prec j' p → j' ∈ A := hq'.2.1
  have hs0 : I.s i0 = classSpeed I (k p) := hq'.2.2
  obtain ⟨e, he⟩ : ∃ e, e = Ev I A μ S p i0 := ⟨_, rfl⟩
  have hmin' : ∀ j i, j ∉ A → (∀ j', I.prec j' j → j' ∈ A) → I.s i = classSpeed I (k j) →
      e ≤ Ev I A μ S j i := by
    intro j i hj ha hi
    rw [he]
    exact hmin (j, i) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, ha, hi⟩)
  have hHe : ∀ j' ∈ A, S j' ≤ e := by
    intro j' hj'
    rw [he]
    exact h.hh j' hj' p hpA hav i0 hs0
  obtain ⟨μ', S', hμA, hSA, hμp, hSp⟩ : ∃ (μ' : Fin n → Fin m) (S' : Fin n → ℝ),
      (∀ j ∈ A, μ' j = μ j) ∧ (∀ j ∈ A, S' j = S j) ∧ μ' p = i0 ∧ S' p = e := by
    refine ⟨Function.update μ p i0, Function.update S p e, ?_, ?_, by simp, by simp⟩
    · intro j hj
      exact Function.update_of_ne (by rintro rfl; exact hpA hj) _ _
    · intro j hj
      exact Function.update_of_ne (by rintro rfl; exact hpA hj) _ _
  have hCA : ∀ j ∈ A, Cf I μ' S' j = Cf I μ S j := by
    intro j hj
    simp [Cf, hμA j hj, hSA j hj]
  have hCp : Cf I μ' S' p = e + I.p p / I.s i0 := by simp [Cf, hμp, hSp]
  have hlt : e < Cf I μ' S' p := by
    rw [hCp]
    have h1 : 0 < I.p p / I.s i0 := div_pos (I.p_pos p) (I.s_pos i0)
    linarith
  have hSle : ∀ j' ∈ insert p A, S' j' ≤ e := by
    intro j' hj'
    rcases Finset.mem_insert.1 hj' with hjp | hjA
    · rw [hjp, hSp]
    · rw [hSA j' hjA]; exact hHe j' hjA
  have hmono : ∀ j i, Ev I A μ S j i ≤ Ev I (insert p A) μ' S' j i := by
    intro j i
    apply Ev_le _ _ _ _ _ _ _ (Ev_nonneg _ _ _ _ _ _)
    intro j' hj' hc
    rw [← hCA j' hj']
    apply le_Ev _ _ _ _ _ _ _ (Finset.mem_insert_of_mem hj')
    rcases hc with hc | hc
    · left; rw [hμA j' hj']; exact hc
    · right; exact hc
  have lift : ∀ (t : ℝ) (i : Fin m), (∃ j' ∈ A, μ j' = i ∧ S j' ≤ t ∧ t < Cf I μ S j') →
      ∃ j' ∈ insert p A, μ' j' = i ∧ S' j' ≤ t ∧ t < Cf I μ' S' j' := by
    rintro t i ⟨w, hw, h1, h2, h3⟩
    exact ⟨w, Finset.mem_insert_of_mem hw, by rw [hμA w hw]; exact h1, by rw [hSA w hw]; exact h2,
      by rw [hCA w hw]; exact h3⟩
  have rr' : ∀ (t : ℝ) (i : Fin m), (∀ j' ∈ insert p A, S' j' ≤ t) →
      (∃ j' ∈ insert p A, μ' j' = i ∧ t < Cf I μ' S' j') →
      ∃ j' ∈ insert p A, μ' j' = i ∧ S' j' ≤ t ∧ t < Cf I μ' S' j' := by
    intro t i hS hw
    obtain ⟨j', hj', hμ, hl⟩ := hw
    rcases Finset.mem_insert.1 hj' with hjp | hjA
    · exact ⟨j', hj', hμ, hS j' hj', hl⟩
    · apply lift
      apply h.rr t i
      · intro w hw
        have := hS w (Finset.mem_insert_of_mem hw)
        rwa [hSA w hw] at this
      · exact ⟨j', hjA, by rwa [hμA j' hjA] at hμ, by rwa [hCA j' hjA] at hl⟩
  have key : ∀ j i, j ∉ insert p A → (∀ j', I.prec j' j → j' ∈ insert p A) →
      I.s i = classSpeed I (k j) → e ≤ Ev I (insert p A) μ' S' j i := by
    intro j i hjn hav' hi
    have hjA : j ∉ A := fun hh => hjn (Finset.mem_insert_of_mem hh)
    by_cases hall : ∀ j', I.prec j' j → j' ∈ A
    · exact (hmin' j i hjA hall hi).trans (hmono j i)
    · push_neg at hall
      obtain ⟨a, hapre, haA⟩ := hall
      have hap : a = p := by
        rcases Finset.mem_insert.1 (hav' a hapre) with hh | hh
        · exact hh
        · exact absurd hh haA
      rw [hap] at hapre
      have := le_Ev I (insert p A) μ' S' j i p (Finset.mem_insert_self _ _) (Or.inr hapre)
      linarith
  refine ⟨p, hpA, μ', S', fun j hj => ⟨hμA j hj, hSA j hj⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rr', ?_⟩
  · intro j hj
    rcases Finset.mem_insert.1 hj with hjp | hjA
    · rw [hjp, hμp]; exact hs0
    · rw [hμA j hjA]; exact h.v1 j hjA
  · intro j hj
    rcases Finset.mem_insert.1 hj with hjp | hjA
    · rw [hjp, hSp, he]; exact Ev_nonneg _ _ _ _ _ _
    · rw [hSA j hjA]; exact h.v2 j hjA
  · intro a ha b hb hab hμ
    rcases Finset.mem_insert.1 ha with hap | haA <;> rcases Finset.mem_insert.1 hb with hbp | hbA
    · exact absurd (hap.trans hbp.symm) hab
    · right
      rw [hCA b hbA, hap, hSp, he]
      apply le_Ev _ _ _ _ _ _ _ hbA
      left
      rw [hap, hbA |> hμA b, hμp] at hμ
      exact hμ.symm
    · left
      rw [hCA a haA, hbp, hSp, he]
      apply le_Ev _ _ _ _ _ _ _ haA
      left
      rw [hμA a haA, hbp, hμp] at hμ
      exact hμ
    · simp only [hCA a haA, hCA b hbA, hSA a haA, hSA b hbA]
      exact h.v3 a haA b hbA hab (by rwa [hμA a haA, hμA b hbA] at hμ)
  · intro j hj a hprec
    rcases Finset.mem_insert.1 hj with hjp | hjA
    · rw [hjp] at hprec
      refine ⟨Finset.mem_insert_of_mem (hav a hprec), ?_⟩
      rw [hCA a (hav a hprec), hjp, hSp, he]
      exact le_Ev _ _ _ _ _ _ _ (hav a hprec) (Or.inr hprec)
    · obtain ⟨haA, hc⟩ := h.v4 j hjA a hprec
      exact ⟨Finset.mem_insert_of_mem haA, by rw [hCA a haA, hSA j hjA]; exact hc⟩
  · intro j hj t i ht hi hpre hl
    rcases Finset.mem_insert.1 hj with hjp | hjA
    · rw [hjp] at hi hpre
      rw [hjp, hSp] at hl
      have hmi : e ≤ Ev I A μ S p i := hmin' p i hpA hav hi
      obtain ⟨j', hj'A, hc, hlt2⟩ := exists_of_lt_Ev I A μ S p i t ht (lt_of_lt_of_le hl hmi)
      rcases hc with hc | hc
      · apply lift
        apply h.pp p hpA hav t i ht hi
        · intro j' hj'
          rw [← hCA j' (hav j' hj')]; exact hpre j' hj'
        · exact ⟨j', hj'A, hc, hlt2⟩
      · have := hpre j' hc
        rw [hCA j' hj'A] at this
        linarith
    · apply lift
      apply h.ni j hjA t i ht hi
      · intro j' hj'
        rw [← hCA j' (h.v4 j hjA j' hj').1]; exact hpre j' hj'
      · rwa [hSA j hjA] at hl
  · intro j hjn hav' t i ht hi hpre hw
    have hjA : j ∉ A := fun hh => hjn (Finset.mem_insert_of_mem hh)
    by_cases het : e ≤ t
    · exact rr' t i (fun j' hj' => (hSle j' hj').trans het) hw
    · push_neg at het
      by_cases hall : ∀ j', I.prec j' j → j' ∈ A
      · by_cases hA : ∃ w ∈ A, μ w = i ∧ t < Cf I μ S w
        · apply lift
          apply h.pp j hjA hall t i ht hi
          · intro j' hj'
            rw [← hCA j' (hall j' hj')]; exact hpre j' hj'
          · exact hA
        · exfalso
          have h1 : Ev I A μ S j i ≤ t := by
            apply Ev_le _ _ _ _ _ _ _ ht
            intro j' hj' hc
            rcases hc with hc | hc
            · by_contra hh
              exact hA ⟨j', hj', hc, not_le.1 hh⟩
            · rw [← hCA j' hj']; exact hpre j' hc
          have := hmin' j i hjA hall hi
          linarith
      · exfalso
        push_neg at hall
        obtain ⟨a, hapre, haA⟩ := hall
        have hap : a = p := by
          rcases Finset.mem_insert.1 (hav' a hapre) with hh | hh
          · exact hh
          · exact absurd hh haA
        rw [hap] at hapre
        have := hpre p hapre
        linarith
  · intro j' hj' j hj hav' i hi
    exact (hSle j' hj').trans (key j i hj hav' hi)

lemma build (I : Instance n m) (k : Assignment I) : ∀ c : ℕ, ∀ (A : Finset (Fin n))
    (μ : Fin n → Fin m) (S : Fin n → ℝ), (Finset.univ \ A).card ≤ c → Inv I k A μ S →
    ∃ (μ' : Fin n → Fin m) (S' : Fin n → ℝ), Inv I k Finset.univ μ' S' := by
  intro c
  induction c with
  | zero =>
    intro A μ S hc hI
    have : Finset.univ \ A = ∅ := Finset.card_eq_zero.1 (by omega)
    have hA : A = Finset.univ := by
      rw [Finset.sdiff_eq_empty_iff_subset] at this
      exact Finset.eq_univ_of_forall (fun x => this (Finset.mem_univ x))
    subst hA
    exact ⟨μ, S, hI⟩
  | succ c ih =>
    intro A μ S hc hI
    by_cases hA : A = Finset.univ
    · subst hA
      exact ⟨μ, S, hI⟩
    · obtain ⟨p, hpA, μ', S', _, hI'⟩ := step I k A μ S hI hA
      refine ih (insert p A) μ' S' ?_ hI'
      have hlt : (Finset.univ \ insert p A).card < (Finset.univ \ A).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.sdiff_subset_sdiff (subset_refl _)
          (Finset.subset_insert _ _))]
        exact ⟨p, by simp [hpA], by simp⟩
      omega

theorem main {n m : ℕ} (I : Instance n m) (k : Assignment I) :
    ∃ σ : Schedule I, IsSpeedListSchedule I k σ := by
  have hinit : Inv I k (∅ : Finset (Fin n)) (fun _ => ⟨0, I.m_pos⟩) (fun _ => (0:ℝ)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj; simp at hj
    · intro j hj; simp at hj
    · intro i hi; simp at hi
    · intro j hj; simp at hj
    · intro j hj; simp at hj
    · intro j _ _ t i _ _ _ hw
      obtain ⟨j', hj', _⟩ := hw
      simp at hj'
    · intro t i _ hw
      obtain ⟨j', hj', _⟩ := hw
      simp at hj'
    · intro j' hj'; simp at hj'
  obtain ⟨μ, S, hI⟩ := build I k _ ∅ _ _ le_rfl hinit
  refine ⟨⟨μ, S, fun j => hI.v2 j (Finset.mem_univ _),
    fun i j hij hμ => hI.v3 i (Finset.mem_univ _) j (Finset.mem_univ _) hij hμ,
    fun i j hp => (hI.v4 j (Finset.mem_univ _) i hp).2⟩, ?_, ?_⟩
  · intro j
    exact hI.v1 j (Finset.mem_univ _)
  · intro t i j ht hi hpre hlt
    obtain ⟨j', _, h1, h2, h3⟩ := hI.ni j (Finset.mem_univ _) t i ht hi hpre hlt
    exact ⟨j', h1, h2, h3⟩

end UniformPrecSched.Makespan

theorem solution {n m : ℕ} (I : UniformPrecSched.Makespan.Instance n m)
    (k : UniformPrecSched.Makespan.Assignment I) :
    ∃ σ : UniformPrecSched.Makespan.Schedule I,
      UniformPrecSched.Makespan.IsSpeedListSchedule I k σ :=
  UniformPrecSched.Makespan.main I k
