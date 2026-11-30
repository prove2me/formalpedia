-- Prove2me | solution 1 for LearnThenTest.sgt_controls_fwer
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T17:09:24.093192+00:00
-- url     : https://prove2.me/submissions/d63e7b46-bd9e-4fb7-b41c-718b071dcb96

import Mathlib
import Definitions.hex_5a.hex_15.Def_LearnThenTest_Basic

open MeasureTheory ProbabilityTheory Filter

namespace LearnThenTest

theorem _root_.solution (N : ℕ) (δ : ℝ) (hδ : 0 < δ ∧ δ < 1) (δ0 : Fin N → ℝ)
    (hδ0 : ∀ i, 0 ≤ δ0 i) (hsum : ∑ i, δ0 i = δ) (g : Fin N → Fin N → ℝ)
    (hg : ∀ i j, g i j ∈ Set.Icc (0 : ℝ) 1) (hgii : ∀ i, g i i = 0)
    (hgsum : ∀ i, ∑ j, g i j ≤ 1) (pick : SGTState N → Finset (Fin N) → Fin N)
    (hpick : ∀ s S, S.Nonempty → pick s S ∈ S) :
    IsFWERControlling N δ (sgt N pick δ0 g) := by
  classical
  have fiber (s : SGTState N) (S : Finset (Fin N)) :
      MeasurableSet {x | sgtEligible x s = S} := by
    have e : {x | sgtEligible x s = S} =
        ⋂ i : Fin N, {x | (i ∉ s.rej ∧ x i ≤ s.lev i) ↔ i ∈ S} := by
      ext x
      simp [Finset.ext_iff, sgtEligible]
    rw [e]
    apply MeasurableSet.iInter
    intro i
    have h : MeasurableSet {x : Fin N → ℝ | i ∉ s.rej ∧ x i ≤ s.lev i} :=
      (MeasurableSet.const _).inter (measurableSet_le (measurable_pi_apply i) measurable_const)
    by_cases hi : i ∈ S
    · simpa [hi] using h
    · simp only [hi, iff_false]
      exact h.compl
  have events (k : ℕ) (s : SGTState N) (j : Fin N) :
      MeasurableSet {x | j ∈ ((sgtStep pick x)^[k] s).rej} := by
    induction k generalizing s with
    | zero => exact MeasurableSet.const (j ∈ s.rej)
    | succ k ih =>
      let next := fun S : Finset (Fin N) =>
        if S.Nonempty then sgtUpdate s (pick s S) else s
      have e : {x | j ∈ ((sgtStep pick x)^[k+1] s).rej} =
          ⋃ S, {x | sgtEligible x s = S} ∩ {x | j ∈ ((sgtStep pick x)^[k] (next S)).rej} := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff,
          Function.iterate_succ_apply]
        constructor
        · exact fun h => ⟨_, rfl, h⟩
        · rintro ⟨S, rfl, h⟩
          exact h
      rw [e]
      exact MeasurableSet.iUnion fun S => (fiber s S).inter (ih (next S))
  have envelopes (J : Finset (Fin N)) :
      ∃ q : ℕ → Fin N → Fin N → ℝ,
        (∀ t k j, 0 ≤ q t k j) ∧ (∀ t k, ∑ j, q t k j ≤ 1) ∧
        (∀ t k j, q t k j ≤ q (t+1) k j) ∧
        (∀ t k j, k ∉ J → q (t+1) k j = ∑ r, g k r * q t r j) ∧
        (∀ t k j, k ∈ J → q t k j = if k = j then 1 else 0) := by
    let boundary := fun (k j : Fin N) => if k ∈ J ∧ k = j then (1 : ℝ) else 0
    let q : ℕ → Fin N → Fin N → ℝ := Nat.rec boundary (fun _ prev k j =>
      if k ∈ J then boundary k j else ∑ r, g k r * prev r j)
    have pos (t k j) : 0 ≤ q t k j := by
      induction t generalizing k with
      | zero => simp only [q, boundary, Nat.rec_zero]; split <;> norm_num
      | succ t ih =>
        change 0 ≤ if k ∈ J then boundary k j else ∑ r, g k r * q t r j
        split
        · unfold boundary
          split <;> norm_num
        · exact Finset.sum_nonneg fun r _ => mul_nonneg (hg k r).1 (ih r)
    have mass (t k) : ∑ j, q t k j ≤ 1 := by
      have b (k : Fin N) : ∑ j, boundary k j ≤ 1 := by
        by_cases hk : k ∈ J <;> simp [boundary, hk]
      induction t generalizing k with
      | zero => exact b k
      | succ t ih =>
        change (∑ j, if k ∈ J then boundary k j else ∑ r, g k r * q t r j) ≤ 1
        split_ifs with hk
        · exact b k
        · rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
          exact (Finset.sum_le_sum fun r _ => mul_le_of_le_one_right (hg k r).1 (ih r)).trans
            (hgsum k)
    refine ⟨q, pos, mass, ?_, ?_, ?_⟩
    · intro t k j
      induction t generalizing k with
      | zero =>
        change boundary k j ≤ if k ∈ J then boundary k j else ∑ r, g k r * q 0 r j
        split_ifs with hk
        · rfl
        · simpa [boundary, hk] using
            (Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) => mul_nonneg (hg k r).1 (pos 0 r j))
      | succ t ih =>
        by_cases hk : k ∈ J
        · simp [q, hk]
        · change (if k ∈ J then _ else _) ≤ (if k ∈ J then _ else _)
          simp only [if_neg hk]
          exact Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (ih r) (hg k r).1
    · intro t k j hk
      simp [q, hk]
    · intro t k j hk
      cases t <;> simp [q, boundary, hk]
  refine ⟨events N ⟨∅, δ0, g⟩, ?_⟩
  intro μ hμ J hsupp hvalid
  obtain ⟨q, pos, mass, inc, step, boundary⟩ := envelopes J
  let Q := fun k j => ⨆ t, q t k j
  have conv (k j) : Filter.Tendsto (fun t => q t k j) Filter.atTop (nhds (Q k j)) := by
    apply tendsto_atTop_ciSup (monotone_nat_of_le_succ fun t => inc t k j)
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (Finset.single_le_sum (f := q t k) (fun i _ => pos t k i)
      (Finset.mem_univ j)).trans (mass t k)
  have posQ (k j) : 0 ≤ Q k j := ge_of_tendsto' (conv k j) fun t => pos t k j
  have massQ (k) : ∑ j, Q k j ≤ 1 :=
    le_of_tendsto' (tendsto_finsetSum _ fun j _ => conv k j) fun t => mass t k
  have boundQ (k j) (hk : k ∈ J) : Q k j = if k = j then 1 else 0 := by
    apply tendsto_nhds_unique (conv k j)
    simpa only [boundary _ _ _ hk] using
      (tendsto_const_nhds (f := atTop (α := ℕ)) (x := if k = j then (1 : ℝ) else 0))
  have harmonic (k j) (hk : k ∉ J) : Q k j = ∑ r, g k r * Q r j := by
    apply tendsto_nhds_unique ((conv k j).comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_def, step _ _ _ hk] using
      (tendsto_finsetSum Finset.univ fun r _ => (conv r j).const_mul (g k r))
  let b := fun j => ∑ k, δ0 k * Q k j
  have bpos (j) : 0 ≤ b j := Finset.sum_nonneg fun k _ => mul_nonneg (hδ0 k) (posQ k j)
  have bmass : ∑ j, b j ≤ δ := by
    unfold b
    rw [Finset.sum_comm, ← hsum]
    simp_rw [← Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (hδ0 k) (massQ k)
  have row (s : SGTState N) (i k : Fin N) (v : Fin N → ℝ)
      (hv : ∀ r, 0 ≤ v r) (hw : ∀ r j, s.wt r j ∈ Set.Icc (0 : ℝ) 1)
      (hi : ∑ j, s.wt i j * v j ≤ v i) (hk : ∑ j, s.wt k j * v j ≤ v k) :
      ∑ j, (sgtUpdate s i).wt k j * v j ≤ v k := by
    by_cases hr : k ∈ insert i s.rej
    · simpa only [sgtUpdate, hr, not_true_eq_false, false_and, if_false, zero_mul, Finset.sum_const_zero] using hv k
    have hki : k ≠ i := fun h => hr (h ▸ Finset.mem_insert_self ..)
    let a := s.wt k i
    let c := s.wt i k
    have ha : 0 ≤ a := (hw k i).1
    have hc : 0 ≤ c := (hw i k).1
    have hd : 0 ≤ 1 - a*c := sub_nonneg.mpr
      (mul_le_one₀ (hw k i).2 hc (hw i k).2)
    obtain hz | hd := hd.eq_or_lt
    · have hz' : 1 - s.wt k i * s.wt i k = 0 := hz.symm
      simpa [sgtUpdate, hz'] using hv k
    have point (j : Fin N) :
        (1-a*c) * ((sgtUpdate s i).wt k j * v j) +
          (if j = i then a * v i else 0) + (if j = k then a*c*v k else 0) ≤
          s.wt k j * v j + a * (s.wt i j * v j) := by
      have hp := mul_nonneg (hw k j).1 (hv j)
      have hp' := mul_nonneg ha (mul_nonneg (hw i j).1 (hv j))
      by_cases hji : j = i
      · subst j
        simpa [sgtUpdate, hki.symm, a] using hp'
      by_cases hjk : j = k
      · subst j
        simp [sgtUpdate, hki, a, c]
        nlinarith
      by_cases hj : j ∈ insert i s.rej
      · simpa only [sgtUpdate, hj, not_true_eq_false, false_and, and_false, if_false, zero_mul, mul_zero, if_neg hji, if_neg hjk, add_zero] using add_nonneg hp hp'
      simp only [sgtUpdate, not_false_eq_true, hr, hj, if_pos (Ne.symm hjk), true_and, and_self,
        if_true, if_neg hji, if_neg hjk, add_zero]
      try rw [if_pos (Ne.symm hjk)]
      change (1-a*c) * (((s.wt k j + a*s.wt i j)/(1-a*c)) * v j) ≤ _
      apply le_of_eq
      field_simp [hd.ne']
      <;> ring
    have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ => point j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at hh
    apply le_of_mul_le_mul_left (a := 1-a*c) _ hd
    nlinarith [mul_le_mul_of_nonneg_left hi ha]
  have budget (s : SGTState N) (i j : Fin N) (hl : ∀ r, 0 ≤ s.lev r)
      (hw : ∀ r a, 0 ≤ s.wt r a) (hi : ∑ a, s.wt i a * Q a j ≤ Q i j) :
      ∑ a, (sgtUpdate s i).lev a * Q a j ≤ ∑ a, s.lev a * Q a j := by
    have point (a : Fin N) :
        (sgtUpdate s i).lev a * Q a j + (if a = i then s.lev i * Q i j else 0) ≤
          s.lev a * Q a j + s.lev i * (s.wt i a * Q a j) := by
      by_cases hai : a = i
      · subst a
        simp [sgtUpdate, mul_nonneg (hl i) (mul_nonneg (hw i i) (posQ i j))]
      by_cases ha : a ∈ insert i s.rej
      · simpa only [sgtUpdate, if_neg (not_not_intro ha), if_neg hai, zero_mul, add_zero] using add_nonneg (mul_nonneg (hl a) (posQ a j))
          (mul_nonneg (hl i) (mul_nonneg (hw i a) (posQ a j)))
      · simp only [sgtUpdate, if_pos ha, if_neg hai, add_zero, add_mul, mul_assoc, le_refl]
    have hh := Finset.sum_le_sum (s := Finset.univ) fun a _ => point a
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      ← Finset.mul_sum] at hh
    linarith [mul_le_mul_of_nonneg_left hi (hl i)]
  let B : Set (Fin N → ℝ) := ⋃ j ∈ J, {x | x j ≤ b j}
  have hmB : MeasurableSet B := Finset.measurableSet_biUnion _ fun j _ =>
    measurableSet_le (measurable_pi_apply j) measurable_const
  have sub : Bᶜ ⊆ {x | sgt N pick δ0 g x ⊆ Jᶜ} := by
    intro x hx
    have avoid (k) (s : SGTState N) (hs : s.rej ⊆ Jᶜ) (hl : ∀ r, 0 ≤ s.lev r)
        (hw : ∀ r j, s.wt r j ∈ Set.Icc (0 : ℝ) 1)
        (hm : ∀ r, ∑ j, s.wt r j ≤ 1)
        (hr : ∀ k, k ∉ J → ∀ j, ∑ r, s.wt k r * Q r j ≤ Q k j)
        (hb : ∀ j, ∑ r, s.lev r * Q r j ≤ b j) :
        ((sgtStep pick x)^[k] s).rej ⊆ Jᶜ := by
      induction k generalizing s with
      | zero => exact hs
      | succ k ih =>
        rw [Function.iterate_succ_apply]
        unfold sgtStep
        split_ifs with he
        · let i := pick s (sgtEligible x s)
          have hel := hpick s _ he
          have htest : x i ≤ s.lev i := (Finset.mem_filter.mp hel).2.2
          have hi : i ∉ J := by
            intro hij
            apply hx
            have hsingle := Finset.single_le_sum
              (f := fun r => s.lev r * Q r i) (fun r _ => mul_nonneg (hl r) (posQ r i))
              (Finset.mem_univ i)
            rw [boundQ i i hij, if_pos rfl, mul_one] at hsingle
            exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hij, htest.trans (hsingle.trans (hb i))⟩⟩
          have hm' (r) : ∑ j, (sgtUpdate s i).wt r j ≤ 1 := by
            simpa using row s i r (fun _ => 1) (fun _ => zero_le_one) hw
              (by simpa using hm i) (by simpa using hm r)
          have hn' (r a) : 0 ≤ (sgtUpdate s i).wt r a := by
            simp only [sgtUpdate]
            split_ifs
            · exact div_nonneg (add_nonneg (hw r a).1 (mul_nonneg (hw r i).1 (hw i a).1))
                (sub_nonneg.mpr (mul_le_one₀ (hw r i).2 (hw i r).1 (hw i r).2))
            · rfl
          apply ih (sgtUpdate s i)
          · exact Finset.insert_subset (Finset.mem_compl.mpr hi) hs
          · intro a
            simp only [sgtUpdate]
            split_ifs
            all_goals first | exact le_rfl | exact add_nonneg (hl _) (mul_nonneg (hl _) (hw _ _).1)
          · exact fun r a => ⟨hn' r a, (Finset.single_le_sum (fun j _ => hn' r j)
                (Finset.mem_univ a)).trans (hm' r)⟩
          · exact hm'
          · exact fun r hrs j => row s i r (fun a => Q a j) (fun a => posQ a j) hw
              (hr i hi j) (hr r hrs j)
          · exact fun j => (budget s i j hl (fun r a => (hw r a).1) (hr i hi j)).trans (hb j)
        · exact ih s hs hl hw hm hr hb
    exact avoid N ⟨∅, δ0, g⟩ (Finset.empty_subset _) hδ0 hg hgsum
      (fun k hk j => (harmonic k j hk).ge) (fun _ => le_rfl)
  have bound : μ B ≤ ENNReal.ofReal δ := by
    apply (measure_biUnion_finset_le _ _).trans
    calc
      _ ≤ ∑ j ∈ J, ENNReal.ofReal (b j) := Finset.sum_le_sum fun j hj =>
        hvalid j hj _ ⟨bpos j, (Finset.single_le_sum (fun i _ => bpos i)
          (Finset.mem_univ j)).trans (bmass.trans hδ.2.le)⟩
      _ = ENNReal.ofReal (∑ j ∈ J, b j) := (ENNReal.ofReal_sum_of_nonneg fun j _ => bpos j).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ J) (fun j _ _ => bpos j)).trans bmass)
  apply le_trans _ (measure_mono sub)
  rw [prob_compl_eq_one_sub hmB, ENNReal.ofReal_sub _ hδ.1.le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left bound 1

end LearnThenTest
