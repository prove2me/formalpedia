-- Prove2me | solution 1 for PrimeGaps.extraction
-- status  : ACCEPTED   (prove)
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:52:15.847288+00:00
-- url     : https://prove2.me/submissions/2f7bb13f-406d-47c0-9709-8097e700f334

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
import Theorems.hex_d5.hex_eb.Thm_PrimeGaps_overlap_sixty

set_option autoImplicit false
section
/-! Common definitions. A finite set of integers has no repeated entries.
Residues are represented by natural numbers from 0 to p - 1. -/
namespace PrimeGaps
open Finset



private theorem res_lt {p : ℕ} (hp : 0 < p) (x : ℤ) : res p x < p := by
  have h := Int.emod_lt_of_pos x (show (0:ℤ) < p by omega)
  unfold res
  omega





private theorem Miss.mono {s t : Finset ℤ} {p : ℕ} (h : Miss s p) (hsub : t ⊆ s) :
    Miss t p := by
  obtain ⟨r, hr, hm⟩ := h
  exact ⟨r, hr, fun x hx => hm x (hsub hx)⟩



private theorem card_dilate {q : ℕ} (hq : 0 < q) (s : Finset ℤ) :
    (dilate q s).card = s.card := by
  apply card_image_of_injective
  exact fun _ _ h => mul_left_cancel₀ (show (q : ℤ) ≠ 0 by omega) h

end PrimeGaps
end

section
/-! A simultaneous residue deletion saves one element. We mark every point
when a class is strictly cheaper than budget. Otherwise we mark exactly
the points lying in a class of minimum allowed size. -/
namespace PrimeGaps
open Finset
variable {s : Finset ℤ} {p a : ℕ}



private theorem bucket_sum (s : Finset ℤ) (hp : 0 < p) :
    ∑ r ∈ range p, (bucket s p r).card = s.card :=
  (card_eq_sum_card_fiberwise (s := s) (t := range p) (f := res p)
    (fun x _ => mem_range.mpr (res_lt hp x))).symm

private theorem small_bucket (hp : 0 < p) (h : s.card < p * (a + 1)) :
    ∃ r < p, (bucket s p r).card ≤ a := by
  by_contra! hbad
  have b : ∑ _r ∈ range p, (a + 1) ≤ ∑ r ∈ range p, (bucket s p r).card :=
    sum_le_sum (fun r hr => hbad r (mem_range.mp hr))
  rw [bucket_sum s hp, sum_const, card_range, nsmul_eq_mul, Nat.cast_id] at b
  omega

private theorem miss_large (h : s.card < p) : Miss s p := by
  obtain ⟨r, hr, hc⟩ := small_bucket (s := s) (a := 0) (p := p) (by omega) (by simpa)
  refine ⟨r, hr, fun x hx he => ?_⟩
  have ht : 0 < (bucket s p r).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, he⟩⟩
  omega



private theorem marked_sub (s : Finset ℤ) (p a : ℕ) : marked s p a ⊆ s :=
  filter_subset _ _

/-- The arithmetic hypotheses isolate the finite weight checks from the
double-counting proof. The intended weight is a * ((a+1)*p - m). -/
private theorem marked_bound {m w : ℕ} (hs : s.card = m) (hp : 0 < p)
    (hw : w ≤ m) (hb : w + a * m ≤ p * (a * (a+1))) :
    w ≤ (marked s p a).card := by
  classical
  by_cases cheap : ∃ r < p, (bucket s p r).card < a
  · obtain ⟨r, hr, hc⟩ := cheap
    have sub : s ⊆ marked s p a := fun x hx =>
      mem_filter.mpr ⟨hx, r, hr, hc.le, Or.inl hc⟩
    exact (show w ≤ s.card by omega).trans (card_le_card sub)
  push Not at cheap
  have per (r : ℕ) (hr : r ∈ range p) :
      a * (a + 1) ≤ a * (bucket s p r).card + (bucket (marked s p a) p r).card := by
    have hr' := mem_range.mp hr
    have h := cheap r hr'
    by_cases hmin : (bucket s p r).card = a
    · have sub : bucket s p r ⊆ bucket (marked s p a) p r := by
        intro x hx
        have hx' := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_filter.mpr
          ⟨hx'.1, r, hr', hmin.le, Or.inr hx⟩, hx'.2⟩
      have hh := card_le_card sub
      rw [hmin, Nat.mul_add, Nat.mul_one]
      omega
    · exact (Nat.mul_le_mul_left a (by omega : a+1 ≤ (bucket s p r).card)).trans
        (Nat.le_add_right _ _)
  have hh := sum_le_sum per
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_id, sum_add_distrib, ← mul_sum,
      bucket_sum _ hp, bucket_sum _ hp, hs] at hh
  omega



private theorem joint_of_overlap {b q n : ℕ}
    (ho : ¬ Disjoint (marked s p a) (marked s q b))
    (h : n + a + b ≤ s.card + 1) : Joint s p q n := by
  classical
  obtain ⟨x, hx, hy⟩ := not_disjoint_iff.mp ho
  obtain ⟨r, hr, hr1, hr2⟩ := (mem_filter.mp hx).2
  obtain ⟨u, hu, hu1, hu2⟩ := (mem_filter.mp hy).2
  let c := bucket s p r
  let d := bucket s q u
  have bound : n + (c ∪ d).card ≤ s.card := by
    have h1 := card_union_le c d
    have h2 := card_union_add_card_inter c d
    change c.card ≤ a at hr1
    change d.card ≤ b at hu1
    rcases hr2 with hc | hc
    · change c.card < a at hc
      omega
    rcases hu2 with hd | hd
    · change d.card < b at hd
      omega
    have := card_pos.mpr (show (c ∩ d).Nonempty from ⟨x, mem_inter.mpr ⟨hc, hd⟩⟩)
    omega
  have hh := le_card_sdiff (c ∪ d) s
  obtain ⟨t, ht, htn⟩ := exists_subset_card_eq (show n ≤ (s \ (c ∪ d)).card by omega)
  refine ⟨t, ht.trans sdiff_subset, htn, ⟨r, hr, ?_⟩, ⟨u, hu, ?_⟩⟩
  · intro y hy he
    have hys := mem_sdiff.mp (ht hy)
    exact hys.2 (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hys.1, he⟩)))
  · intro y hy he
    have hys := mem_sdiff.mp (ht hy)
    exact hys.2 (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hys.1, he⟩)))

private theorem overlap_two {p q a b n m u v : ℕ} (hs : s.card = m)
    (hp : 0 < p) (hq : 0 < q)
    (h1 : u ≤ m ∧ u + a*m ≤ p*(a*(a+1)))
    (h2 : v ≤ m ∧ v + b*m ≤ q*(b*(b+1)))
    (hw : m < u+v) (hb : n+a+b ≤ m+1) : Joint s p q n := by
  apply joint_of_overlap (a := a) (b := b) _ (by omega)
  intro hd
  have hx := marked_bound hs hp h1.1 h1.2
  have hy := marked_bound hs hq h2.1 h2.2
  have h := card_le_card (union_subset (marked_sub s p a) (marked_sub s q b))
  rw [card_union_of_disjoint hd] at h
  omega



end PrimeGaps
end

section
/-! Extracting 50 admissible offsets from arbitrary integer sets.
The continuation in each step handles every subset of the new size. -/
namespace PrimeGaps
open Finset
variable {s : Finset ℤ} {m n p q : ℕ} {ps : List ℕ}



private theorem Select.reorder {qs : List ℕ} (h : Select s ps) (hsub : ∀ i ∈ qs, i ∈ ps) :
    Select s qs := by
  obtain ⟨t, ht, hc, hm⟩ := h
  exact ⟨t,ht,hc,fun i hi => hm i (hsub i hi)⟩

private theorem finish (h : s.card = 50) : Select s [] :=
  ⟨s, Subset.rfl, h, by simp⟩

private theorem one (p a n : ℕ) (hs : s.card = m)
    (bounds : 0 < p ∧ m < p * (a+1) ∧ n + a ≤ m)
    (rest : ∀ t : Finset ℤ, t.card = n → Select t ps) :
    Select s (p :: ps) := by
  obtain ⟨r, hr, hc⟩ := small_bucket bounds.1 (s := s) (a := a) (hs ▸ bounds.2.1)
  have cut := le_card_sdiff (bucket s p r) s
  have hn := bounds.2.2
  obtain ⟨t, ht, htn⟩ := exists_subset_card_eq
    (show n ≤ (s \ bucket s p r).card by omega)
  obtain ⟨b, hb, hbn, hm⟩ := rest t htn
  refine ⟨b, (hb.trans ht).trans sdiff_subset, hbn, ?_⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · refine ⟨r, hr, fun x hx he => ?_⟩
    have h := mem_sdiff.mp (ht (hb hx))
    exact h.2 (mem_filter.mpr ⟨h.1,he⟩)
  · exact hm i hi

private theorem two (h : Joint s p q n)
    (rest : ∀ t : Finset ℤ, t.card = n → Select t ps) :
    Select s (p :: q :: ps) := by
  obtain ⟨t, ht, htn, hp, hq⟩ := h
  obtain ⟨b,hb,hbn,hm⟩ := rest t htn
  refine ⟨b,hb.trans ht,hbn,?_⟩
  intro i hi
  simp only [List.mem_cons] at hi
  rcases hi with rfl | rfl | hi
  · exact hp.mono hb
  · exact hq.mono hb
  · exact hm i hi

private theorem last_pair (hs : s.card = 51) : Select s [31,47] := by
  refine two (n := 50) (overlap_two (a:=1) (b:=1) (u:=11) (v:=43)
    hs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  exact fun _ h => finish h

private theorem sixty (hs : s.card = 60) : Select s [11,37,41,19,29,43,31,47] := by
  rcases overlap_sixty hs with h | h | h
  · refine Select.reorder (ps := [11,37,19,29,41,43,31,47]) ?_ (by decide)
    refine two h fun _ h55 => one 19 2 53 h55 (by decide) fun _ h53 =>
      one 29 1 52 h53 (by decide) fun _ h52 => ?_
    exact two (n := 51) (overlap_two (a:=1) (b:=1) (u:=30) (v:=34)
      h52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (fun _ h51 => last_pair h51)
  · refine Select.reorder (ps := [11,41,19,29,37,43,31,47]) ?_ (by decide)
    refine two h fun _ h55 => one 19 2 53 h55 (by decide) fun _ h53 =>
      one 29 1 52 h53 (by decide) fun _ h52 => ?_
    exact two (n := 51) (overlap_two (a:=1) (b:=1) (u:=22) (v:=34)
      h52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (fun _ h51 => last_pair h51)
  · refine Select.reorder (ps := [37,41,31,43,47,29,19,11]) ?_ (by decide)
    refine two h fun _ h59 => one 31 1 58 h59 (by decide) fun _ h58 => ?_
    refine two (n := 57) (overlap_two (a:=1) (b:=1) (u:=28) (v:=36)
      h58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
    exact fun _ h57 => one 29 1 56 h57 (by decide) fun _ h56 =>
      one 19 2 54 h56 (by decide) fun _ h54 =>
      one 11 4 50 h54 (by decide) fun _ h50 => finish h50



private theorem ninetyNine (hs : s.card = 99) : Select s tailPrimes :=
  one 5 19 80 hs (by decide) fun _ h80 =>
  one 17 4 76 h80 (by decide) fun _ h76 =>
  one 7 10 66 h76 (by decide) fun _ h66 =>
  one 23 2 64 h66 (by decide) fun _ h64 =>
  one 13 4 60 h64 (by decide) fun _ h60 => sixty h60

private theorem oneFortyEight (hs : s.card = 148) : Select s (3 :: tailPrimes) :=
  one 3 49 99 hs (by decide) fun _ h99 => ninetyNine h99



set_option maxRecDepth 4096 in
private theorem primes_complete : ∀ k : Fin 51, k.val.Prime → k.val ∈ primes50 := by
  decide +kernel

private theorem admissible_of_small (hs : s.card ≤ 50)
    (hm : ∀ p ∈ primes50, Miss s p) : Admissible s := by
  intro p hp
  by_cases h : p ≤ 50
  · exact hm p (primes_complete ⟨p,by omega⟩ hp)
  · exact miss_large (by omega)

private theorem Select.complete (h : Select s primes50) :
    ∃ t ⊆ s, t.card = 50 ∧ Admissible t := by
  obtain ⟨t,ht,hc,hm⟩ := h
  exact ⟨t,ht,hc,admissible_of_small hc.le hm⟩

private theorem Select.prepend (h : Select s ps) (hd : Miss s p) : Select s (p :: ps) := by
  obtain ⟨t,ht,hc,hm⟩ := h
  refine ⟨t,ht,hc,?_⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · exact hd.mono ht
  · exact hm i hi

private theorem miss_factor (s : Finset ℤ) (hp : 1 < p) (h : p ∣ q) : Miss (dilate q s) p := by
  refine ⟨1,hp,?_⟩
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  have hdiv : (p : ℤ) ∣ (q : ℤ) * y :=
    dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr h) y
  simp [res, Int.emod_eq_zero_of_dvd hdiv]



private theorem Threshold.pos {r : ℕ} (h : Threshold q r) : 0 < q ∧ 1 < r := by
  unfold Threshold at h
  omega

/-- Theorem 1 of the paper. All three thresholds, with no sieve hypothesis. -/
theorem extraction {r : ℕ} (h : Threshold q r) (hs : s.card = r) :
    ∃ t ⊆ s, t.card = 50 ∧ Admissible (dilate q t) := by
  have hd := card_dilate h.pos.1 s
  have hsel : Select (dilate q s) primes50 := by
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact one 2 147 148 (hd.trans hs) (by decide) fun _ h148 => oneFortyEight h148
    · exact (oneFortyEight (hd.trans hs)).prepend (miss_factor s (by decide) (by decide))
    · exact ((ninetyNine (hd.trans hs)).prepend (miss_factor s (by decide) (by decide))).prepend
        (miss_factor s (by decide) (by decide))
  obtain ⟨b,hb,hc,hm⟩ := hsel.complete
  obtain ⟨t,ht,he⟩ := subset_image_iff.mp hb
  change dilate q t = b at he
  rw [← he, card_dilate h.pos.1] at hc
  exact ⟨t,ht,hc,he.symm ▸ hm⟩



end PrimeGaps
end

theorem solution : ∀ {s : Finset ℤ} {q r : ℕ},
  PrimeGaps.Threshold q r → s.card = r → ∃ t ⊆ s, t.card = 50 ∧ PrimeGaps.Admissible (PrimeGaps.dilate q t) := @PrimeGaps.extraction
