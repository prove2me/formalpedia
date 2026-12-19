-- Prove2me | solution 1 for PosNegVotes.claim_11_formula7_all_or_none
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:03:40.223247+00:00
-- url     : https://prove2.me/submissions/38397e85-f295-4a2d-a58a-c232beae81b6

import Mathlib
import Definitions.hex_66.hex_2f.Def_PosNegVotes_BaseEJR

set_option maxHeartbeats 1000000
open PosNegVotes Finset

private lemma claimForm {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (E : Election V C) (S : Finset V) (hs : S.Nonempty) (hv : S ≠ univ) :
    let n : ℝ := Fintype.card V
    let m : ℝ := Fintype.card C
    let s : ℝ := S.card
    let k : ℝ := E.k
    let a : ℝ := (E.commonApproved S).card
    let d : ℝ := (E.commonDisapproved S).card
    E.baseClaim S = max (d-k) (min (s/n*(a+d))
      (max (a+k-m) (max (s/n*k) (s/(2*n-s)*(d+k))))) := by
  have hsum : (E.commonApproved S).card + (E.commonDisapproved S).card ≤ Fintype.card C := by
    obtain ⟨i, hi⟩ := hs
    have hd : Disjoint (E.commonApproved S) (E.commonDisapproved S) := by
      apply disjoint_left.mpr
      intro c h h'
      exact disjoint_left.mp (E.disjoint_AD i) ((mem_filter.mp h).2 i hi) ((mem_filter.mp h').2 i hi)
    rw [← card_union_of_disjoint hd]; exact card_le_univ _
  have hlt : S.card < Fintype.card V := by
    simpa using card_lt_card (ssubset_univ_iff.mpr hv)
  dsimp only [Election.baseClaim]
  set n := (Fintype.card V : ℝ)
  set s := (S.card : ℝ)
  set m := (Fintype.card C : ℝ)
  set k := (E.k : ℝ)
  set a := ((E.commonApproved S).card : ℝ)
  set d := ((E.commonDisapproved S).card : ℝ)
  have hs' : 0 < s := by unfold s; exact_mod_cast card_pos.mpr hs
  have hn : s < n := by unfold s n; exact_mod_cast hlt
  have hm : a + d ≤ m := by unfold a d m; exact_mod_cast hsum
  have hk : 0 ≤ k := by positivity
  have ha : 0 ≤ a := by positivity
  have hd : 0 ≤ d := by positivity
  have hn' : 0 < n := by linarith
  have hv' : 0 < n-s := by linarith
  have ht : 0 < 2*n-s := by linarith
  have hpart : s/n*k + (n-s)/n*k = k := by field_simp; ring
  have hdiv : 0 < s/n := by positivity
  have hpart' : s/n*d + (n-s)/n*d = d := by field_simp; ring
  have hhigh : n/(n-s)*k ≤ d ↔ k ≤ (n-s)/n*d := by field_simp
  have hmid : s/(2*n-s)*(d+k) = s/n*k + s/(2*n-s)*(d - (n-s)/n*k) := by
    field_simp; ring
  have hdiff : s/n*(a+d) - s/(2*n-s)*(d+k) =
      s/(2*n-s)*((2*n-s)/n*a + (n-s)/n*d - k) := by
    apply mul_left_cancel₀ ht.ne'
    field_simp; ring
  have hdiff' : s/(2*n-s)*(d+k) - (d-k) =
      (2*n)/(2*n-s)*(k-(n-s)/n*d) := by field_simp; ring
  split
  next h =>
    have hh := hhigh.mp h
    have hk' : k ≤ d := by linarith [mul_nonneg hdiv.le hd]
    have hz : s/(2*n-s)*(d+k) ≤ d-k := by
      linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (2*n)/(2*n-s) by positivity) (sub_nonpos.mpr hh)]
    symm; apply max_eq_left; apply min_le_of_right_le
    exact max_le (by linarith) (max_le (by linarith [mul_le_mul_of_nonneg_left hk' hdiv.le]) hz)
  next h =>
    have hh := lt_of_not_ge (mt hhigh.mpr h)
    have hy : d-k ≤ s/n*(a+d) := by linarith [mul_nonneg hdiv.le ha]
    have hz : d-k ≤ s/(2*n-s)*(d+k) := by
      linarith [mul_nonneg (show 0 ≤ (2*n)/(2*n-s) by positivity) (sub_nonneg.mpr hh.le)]
    rw [max_eq_right (le_min hy (le_max_of_le_right (le_max_of_le_right hz)))]
    by_cases hdk : (n-s)/n*k ≤ d
    · have he : s/n*k ≤ s/(2*n-s)*(d+k) := by
        linarith [mul_nonneg (show 0 ≤ s/(2*n-s) by positivity) (sub_nonneg.mpr hdk)]
      rw [max_eq_right he, max_eq_right (show a+k-m ≤ s/(2*n-s)*(d+k) by linarith)]
      by_cases hc : (2*n-s)/n*a + (n-s)/n*d ≥ k
      · rw [if_pos ⟨hdk, (lt_of_not_ge h).le, hc⟩, min_eq_right]
        linarith [mul_nonneg (show 0 ≤ s/(2*n-s) by positivity) (sub_nonneg.mpr hc)]
      · have hnz : s/n*(a+d) < s/(2*n-s)*(d+k) := by
          linarith [mul_neg_of_pos_of_neg (show 0 < s/(2*n-s) by positivity) (sub_neg.mpr (lt_of_not_ge hc))]
        rw [min_eq_left hnz.le, if_neg (by tauto)]
        have hnot : ¬ (a+d ≥ k ∧ d ≤ (n-s)/n*k) := by
          rintro ⟨h₁,h₂⟩
          have hm' := mul_le_mul_of_nonneg_left (show k ≤ a+d from h₁) hdiv.le
          linarith [show s/(2*n-s)*(d+k) = s/n*k by rw [le_antisymm h₂ hdk] at hmid ⊢; linarith]
        rw [if_neg (by tauto), if_neg (by tauto), add_comm d a]
    · have he : s/(2*n-s)*(d+k) ≤ s/n*k := by
        linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ s/(2*n-s) by positivity)
          (sub_nonpos.mpr (lt_of_not_ge hdk).le)]
      rw [max_eq_left he, if_neg (by tauto)]
      split
      next hcase =>
        rw [max_eq_right (show a+k-m ≤ s/n*k by linarith [hcase.2.2]),
          min_eq_right (mul_le_mul_of_nonneg_left hcase.1 hdiv.le)]
      next hcase =>
        split
        next hc =>
          rw [max_eq_left (show s/n*k ≤ a+k-m by linarith [hc.2.2.1]), min_eq_right hc.2.2.2]
        next hc =>
          rw [add_comm d a]
          symm; apply min_eq_left
          by_cases hsmall : a+d ≥ k
          · have hlarge : m - (n-s)/n*k ≤ a := le_of_not_ge fun h' =>
              hcase ⟨hsmall, (lt_of_not_ge hdk).le, h'⟩
            exact le_max_of_le_left (le_of_not_ge fun h' => hc ⟨hsmall, (lt_of_not_ge hdk).le, hlarge, h'⟩)
          · exact le_max_of_le_right (mul_le_mul_of_nonneg_left (lt_of_not_ge hsmall).le hdiv.le)

theorem solution {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (E : Election V C) (S : Finset V)
    (h4a : (E.k : ℝ) ≤ (E.commonApproved S).card + (E.commonDisapproved S).card)
    (h4d : ((E.commonDisapproved S).card : ℝ) ≤
      ((Fintype.card V : ℝ) - S.card) / Fintype.card V * E.k)
    (h4m : (Fintype.card C : ℝ) - ((Fintype.card V : ℝ) - S.card) / Fintype.card V * E.k ≤
      (E.commonApproved S).card)
    (Tp Tn : Finset C) (hT : E.IsCase4Admissible S Tp Tn)
    (hopt : ∀ Tp' Tn' : Finset C, E.IsCase4Admissible S Tp' Tn' →
      E.formula7 S Tp Tn ≤ E.formula7 S Tp' Tn') :
    (Finset.univ \ E.commonApproved S) \ E.commonDisapproved S ⊆ Tp ∨
      Disjoint ((Finset.univ \ E.commonApproved S) \ E.commonDisapproved S) Tp := by
  let A := E.commonApproved S
  let D := E.commonDisapproved S
  let L := ((Fintype.card V : ℝ) - S.card) / S.card * E.baseClaim S
  obtain ⟨hD, hA, hk, hn, hB⟩ := hT
  change D ⊆ Tp at hD
  change Disjoint Tp A at hA
  change Tn ⊆ A at hn
  change ↑(Tp.card + Tn.card) ≤ L at hB
  by_contra! hbad
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hbad.1
  obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp hbad.2
  have hxA : x ∉ A := (mem_sdiff.mp (mem_sdiff.mp hx).1).2
  have hyD : y ∉ D := (mem_sdiff.mp hy).2
  have hpD : D.card < Tp.card := card_lt_card (ssubset_iff_of_subset hD |>.mpr ⟨y,hy',hyD⟩)
  have hpm : Tp.card + A.card < Fintype.card C := by
    rw [← card_union_of_disjoint hA, ← card_univ]
    exact card_lt_card (ssubset_iff_of_subset (subset_univ _) |>.mpr
      ⟨x, mem_univ _, by simp [hx', hxA]⟩)
  have hs : S.Nonempty := by
    by_contra h
    have hl : L = 0 := by simp [L, not_nonempty_iff_eq_empty.mp h]
    rw [hl] at hB
    have hh : Tp.card + Tn.card ≤ 0 := by exact_mod_cast hB
    omega
  have hv : S ≠ univ := by
    intro h
    have hl : L = 0 := by simp [L,h]
    rw [hl] at hB
    have hh : Tp.card + Tn.card ≤ 0 := by exact_mod_cast hB
    omega
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  have hlt : (S.card : ℝ) < Fintype.card V := by
    exact_mod_cast (show S.card < Fintype.card V by simpa using card_lt_card (ssubset_univ_iff.mpr hv))
  have hpos' : (0 : ℝ) < Fintype.card V := by linarith
  let q : ℝ := ((Fintype.card V : ℝ) - S.card) / Fintype.card V
  have hq : q ≤ 1 := div_le_one_of_le₀ (by linarith) hpos'.le
  have hq' : 0 ≤ q := div_nonneg (by linarith) hpos'.le
  have hpm' : (Tp.card : ℝ) + A.card + 1 ≤ Fintype.card C := by exact_mod_cast hpm
  change (Fintype.card C : ℝ) - q * E.k ≤ A.card at h4m
  have hkp : Tp.card < E.k := by
    have : (Tp.card : ℝ) + 1 ≤ E.k := by
      linarith [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) E.k)]
    exact_mod_cast this
  have bounds : q * E.k ≤ L ∧ L ≤ (A.card : ℝ) + D.card := by
    have he := claimForm E S hs hv
    dsimp only at he
    change (E.k : ℝ) ≤ (A.card : ℝ) + D.card at h4a
    change (D.card : ℝ) ≤ q * E.k at h4d
    have hratio : (0 : ℝ) ≤ (S.card : ℝ) / Fintype.card V := by positivity
    have hk' := mul_le_mul_of_nonneg_left h4a hratio
    have hdk : (D.card : ℝ) - E.k ≤ 0 := by
      linarith [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) E.k)]
    have hbl : (S.card : ℝ) / Fintype.card V * E.k ≤ E.baseClaim S := by
      rw [he]; exact le_max_of_le_right (le_min hk' (le_max_of_le_right (le_max_left _ _)))
    have hbr : E.baseClaim S ≤ (S.card : ℝ) / Fintype.card V * ((A.card : ℝ) + D.card) := by
      rw [he]; exact max_le (hdk.trans (by positivity)) (min_le_left _ _)
    have hscl : 0 ≤ ((Fintype.card V : ℝ) - S.card) / S.card := div_nonneg (by linarith) hpos.le
    have hmul (v : ℝ) : ((Fintype.card V : ℝ) - S.card) / S.card *
        (S.card / (Fintype.card V : ℝ) * v) = q * v := by unfold q; field_simp
    have hl := mul_le_mul_of_nonneg_left hbl hscl
    have hu := mul_le_mul_of_nonneg_left hbr hscl
    rw [hmul] at hl hu
    exact ⟨hl, hu.trans (mul_le_of_le_one_left (by positivity) hq)⟩
  have hnA : Tn.card < A.card := by
    have h : Tp.card + Tn.card ≤ A.card + D.card := by exact_mod_cast hB.trans bounds.2
    omega
  have formula (P N : Finset C) (hp : D ⊆ P) : E.formula7 S P N =
      min ((A.card : ℝ) - N.card) ((E.k : ℝ) - P.card) := by
    change (D.card : ℝ) + ↑(P \ D).card + min (A.card : ℝ) ((E.k : ℝ) - P.card + N.card) -
      (P.card + (N.card : ℝ)) = _
    rw [card_sdiff_of_subset hp, Nat.cast_sub (card_le_card hp)]
    rcases le_total (A.card : ℝ) ((E.k : ℝ) - P.card + N.card) with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]; ring
    · rw [min_eq_right h, min_eq_right (by linarith)]; ring
  rcases le_total ((A.card : ℝ) - Tn.card) ((E.k : ℝ) - Tp.card) with he | he
  · obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card hnA
    have hd : D ⊆ Tp.erase y := fun c hc => mem_erase.mpr ⟨by rintro rfl; contradiction, hD hc⟩
    have hh := hopt (Tp.erase y) (insert z Tn) ⟨hd, hA.mono_left (erase_subset _ _),
      (card_le_card (erase_subset _ _)).trans hk, insert_subset hz hn, by
        rw [card_erase_of_mem hy', card_insert_of_notMem hz',
          show Tp.card - 1 + (Tn.card + 1) = Tp.card + Tn.card by omega]; exact hB⟩
    rw [formula _ _ hD, formula _ _ hd, min_eq_left he, card_insert_of_notMem hz', Nat.cast_add, Nat.cast_one] at hh
    linarith [hh.trans (min_le_left _ _)]
  · have hfeas : ∃ N ⊆ A, (↑((insert x Tp).card + N.card) : ℝ) ≤ L := by
      refine ⟨∅, empty_subset _, ?_⟩
      rw [card_insert_of_notMem hx', card_empty, add_zero, Nat.cast_add, Nat.cast_one]
      linarith [bounds.1]
    obtain ⟨N, hN, hL⟩ := hfeas
    have hd := hD.trans (subset_insert x Tp)
    have hh := hopt (insert x Tp) N ⟨hd, disjoint_insert_left.mpr ⟨hxA, hA⟩,
      by rw [card_insert_of_notMem hx']; exact hkp, hN, hL⟩
    rw [formula _ _ hD, formula _ _ hd, min_eq_right he, card_insert_of_notMem hx', Nat.cast_add, Nat.cast_one] at hh
    linarith [hh.trans (min_le_right _ _)]
