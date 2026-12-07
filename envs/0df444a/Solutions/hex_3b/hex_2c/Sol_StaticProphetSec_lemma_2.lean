-- Prove2me | solution 1 for StaticProphetSec.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T22:21:19.572713+00:00
-- url     : https://prove2.me/submissions/ebc9bc8b-4294-4f2f-bbb0-2c9e70b5b167

import Mathlib
import Definitions.hex_7b.hex_a6.Def_StaticProphetSec_UT
import Definitions.hex_43.hex_82.Def_StaticProphetSec_AR
import Definitions.hex_18.hex_1e.Def_StaticProphetSec_pbE
import Theorems.hex_99.hex_c6.Thm_StaticProphetSec_lemma_12
import Theorems.hex_90.hex_98.Thm_StaticProphetSec_lemma_13

open StaticProphetSec
open CommitteeVoting.SingleVoter (pbWeight pbPMF pbCDF)

private lemma pbPMF_nonneg' {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (S : Finset ι)
    (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1) (j : ℕ) :
    0 ≤ pbPMF p S j := by
  unfold pbPMF pbWeight
  refine Finset.sum_nonneg fun A hA => mul_nonneg ?_ ?_
  · exact Finset.prod_nonneg fun i hi => (hp i ((Finset.mem_powersetCard.mp hA).1 hi)).1
  · exact Finset.prod_nonneg fun i hi => by linarith [(hp i (Finset.sdiff_subset hi)).2]

private lemma pbPMF_eq_zero_of_lt {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (S : Finset ι)
    {j : ℕ} (hj : S.card < j) :
    pbPMF p S j = 0 := by
  unfold pbPMF
  rw [Finset.powersetCard_eq_empty.mpr hj, Finset.sum_empty]

private lemma pbPMF_insert_zero' {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (S : Finset ι)
    (a : ι) (ha : a ∉ S) :
    pbPMF p (insert a S) 0 = (1 - p a) * pbPMF p S 0 := by
  unfold pbPMF pbWeight
  simp [Finset.prod_insert ha]

private lemma pbPMF_insert_succ' {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (S : Finset ι)
    (a : ι) (ha : a ∉ S) (j : ℕ) :
    pbPMF p (insert a S) (j + 1) =
      (1 - p a) * pbPMF p S (j + 1) + p a * pbPMF p S j := by
  unfold pbPMF
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro A hA
        have hAS : A ⊆ S := (Finset.mem_powersetCard.mp hA).1
        have haA : a ∉ A := fun h => ha (hAS h)
        unfold pbWeight
        have hsdiff : insert a S \ A = insert a (S \ A) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxS, hxA⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxS, hxA⟩
          · rintro (rfl | ⟨hxS, hxA⟩)
            · exact ⟨Or.inl rfl, haA⟩
            · exact ⟨Or.inr hxS, hxA⟩
        rw [hsdiff, Finset.prod_insert (by simp [ha])]; ring
      · apply Finset.sum_congr rfl
        intro A hA
        have hAS : A ⊆ S := (Finset.mem_powersetCard.mp hA).1
        have haA : a ∉ A := fun h => ha (hAS h)
        unfold pbWeight
        have hsdiff : insert a S \ insert a A = S \ A := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxS, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact ⟨hxS, fun hxA => hnot (Or.inr hxA)⟩
          · rintro ⟨hxS, hxA⟩
            exact ⟨Or.inr hxS, by rintro (rfl | h); exact ha hxS; exact hxA h⟩
        rw [hsdiff, Finset.prod_insert haA]; ring
    · intro A hA B hB hAB
      have haA : a ∉ A := fun h => ha ((Finset.mem_powersetCard.mp hA).1 h)
      have haB : a ∉ B := fun h => ha ((Finset.mem_powersetCard.mp hB).1 h)
      have := congrArg (fun s => Finset.erase s a) hAB
      simpa [Finset.erase_insert haA, Finset.erase_insert haB] using this
  · rw [Finset.disjoint_left]
    intro A hA hA'
    rcases Finset.mem_image.mp hA' with ⟨B, _, rfl⟩
    exact ha ((Finset.mem_powersetCard.mp hA).1 (Finset.mem_insert_self a B))

private lemma pbPMF_congr_set' {ι : Type*} [DecidableEq ι] (p q : ι → ℝ) (S : Finset ι)
    (h : ∀ i ∈ S, p i = q i) (j : ℕ) :
    pbPMF p S j = pbPMF q S j := by
  unfold pbPMF pbWeight
  apply Finset.sum_congr rfl
  intro A hA
  have hAS : A ⊆ S := (Finset.mem_powersetCard.mp hA).1
  congr 1
  · exact Finset.prod_congr rfl fun i hi => h i (hAS hi)
  · exact Finset.prod_congr rfl fun i hi => by rw [h i (Finset.sdiff_subset hi)]

private lemma pbES_insert {ι : Type*} [DecidableEq ι] (f : ℕ → ℝ) (p : ι → ℝ)
    (S : Finset ι) (a : ι) (ha : a ∉ S) :
    ∑ j ∈ Finset.range ((insert a S).card + 1), f j * pbPMF p (insert a S) j =
      (1 - p a) * (∑ j ∈ Finset.range (S.card + 1), f j * pbPMF p S j) +
      p a * (∑ j ∈ Finset.range (S.card + 1), f (j + 1) * pbPMF p S j) := by
  rw [Finset.card_insert_of_notMem ha, Finset.sum_range_succ', pbPMF_insert_zero' p S a ha]
  have hsplit : ∑ j ∈ Finset.range (S.card + 1), f (j + 1) * pbPMF p (insert a S) (j + 1) =
      (1 - p a) * (∑ j ∈ Finset.range (S.card + 1), f (j + 1) * pbPMF p S (j + 1)) +
      p a * (∑ j ∈ Finset.range (S.card + 1), f (j + 1) * pbPMF p S j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [pbPMF_insert_succ' p S a ha j]
    ring
  rw [hsplit]
  have hzero : f (S.card + 1) * pbPMF p S (S.card + 1) = 0 := by
    rw [pbPMF_eq_zero_of_lt p S (Nat.lt_succ_self S.card), mul_zero]
  have hshift : f 0 * pbPMF p S 0 +
      ∑ j ∈ Finset.range (S.card + 1), f (j + 1) * pbPMF p S (j + 1) =
      ∑ j ∈ Finset.range (S.card + 1), f j * pbPMF p S j := by
    have h1 := Finset.sum_range_succ' (fun j => f j * pbPMF p S j) (S.card + 1)
    have h2 := Finset.sum_range_succ (fun j => f j * pbPMF p S j) (S.card + 1)
    linarith
  linear_combination (1 - p a) * hshift

private lemma pbPMF_sum_eq_one' {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (S : Finset ι) :
    ∑ j ∈ Finset.range (S.card + 1), pbPMF p S j = 1 := by
  induction S using Finset.induction_on with
  | empty =>
    simp [pbPMF, pbWeight]
  | @insert a S ha ih =>
    have h := pbES_insert (fun _ => (1 : ℝ)) p S a ha
    simp only [one_mul] at h
    rw [h, ih]; ring

private lemma pbPMF_equiv {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (p : ι → ℝ) (S : Finset ι) (e : κ ≃ {a : ι // a ∈ S}) [Fintype κ] (j : ℕ) :
    pbPMF (fun c => p (e c).1) Finset.univ j = pbPMF p S j := by
  let emb : κ ↪ ι := ⟨fun c => (e c).1, fun c1 c2 h => e.injective (Subtype.ext h)⟩
  have hemb_apply : ∀ c, emb c = (e c).1 := fun _ => rfl
  unfold pbPMF
  refine Finset.sum_bij (fun A _ => A.map emb) ?_ ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_powersetCard] at hA ⊢
    refine ⟨?_, by rw [Finset.card_map, hA.2]⟩
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨c, _, rfl⟩
    exact (e c).2
  · intro A _ B _ hAB
    ext c
    have hiff : emb c ∈ A.map emb ↔ emb c ∈ B.map emb := by rw [hAB]
    simpa [Finset.mem_map_equiv] using hiff
  · intro B hB
    rw [Finset.mem_powersetCard] at hB
    let A : Finset κ := Finset.univ.filter fun c => emb c ∈ B
    have hmap : A.map emb = B := by
      ext x
      simp only [Finset.mem_map, A, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c, hc, rfl⟩; exact hc
      · intro hxB
        refine ⟨e.symm ⟨x, hB.1 hxB⟩, ?_, ?_⟩
        · rw [hemb_apply]; simpa using hxB
        · rw [hemb_apply]; simp
    refine ⟨A, ?_, hmap⟩
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [← hB.2, ← hmap, Finset.card_map]
  · intro A _
    unfold pbWeight
    congr 1
    · rw [Finset.prod_map]; rfl
    · have hsdiff : S \ A.map emb = (Finset.univ \ A).map emb := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hxS, hnot⟩
          refine ⟨e.symm ⟨x, hxS⟩, ?_, ?_⟩
          · intro hmem
            apply hnot
            exact ⟨e.symm ⟨x, hxS⟩, hmem, by rw [hemb_apply]; simp⟩
          · rw [hemb_apply]; simp
        · rintro ⟨c, hcA, rfl⟩
          refine ⟨(e c).2, ?_⟩
          rintro ⟨c', hc'A, heq⟩
          have : c' = c := emb.injective heq
          exact hcA (this ▸ hc'A)
      rw [hsdiff, Finset.prod_map]; rfl

private lemma pbE_two_var {n : ℕ} (f : ℕ → ℝ) (q : Fin n → ℝ) (i1 i2 : Fin n) (hne : i1 ≠ i2) :
    let S : Finset (Fin n) := (Finset.univ.erase i1).erase i2
    let E0 := ∑ j ∈ Finset.range (S.card + 1), f j * pbPMF q S j
    let E1 := ∑ j ∈ Finset.range (S.card + 1), (f (j + 1) - f j) * pbPMF q S j
    let E2 := ∑ j ∈ Finset.range (S.card + 1), (f (j + 2) + f j - 2 * f (j + 1)) * pbPMF q S j
    ∀ x y : ℝ,
      pbE f (Function.update (Function.update q i1 x) i2 y) =
        E0 + E1 * (x + y) + E2 * (x * y) := by
  intro S E0 E1 E2 x y
  set r := Function.update (Function.update q i1 x) i2 y
  have hi2S : i2 ∉ S := Finset.notMem_erase i2 _
  have hi1S : i1 ∉ S := fun h => (Finset.notMem_erase i1 _) (Finset.mem_of_mem_erase h)
  have hi1_ins : i1 ∉ insert i2 S := by
    simp only [Finset.mem_insert, not_or]; exact ⟨hne, hi1S⟩
  have huniv : Finset.univ = insert i1 (insert i2 S) := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_insert, S, Finset.mem_erase, true_iff]
    by_cases h1 : a = i1
    · exact Or.inl h1
    · by_cases h2 : a = i2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h2, h1, trivial⟩)
  have hr1 : r i1 = x := by dsimp [r]; rw [Function.update_of_ne hne, Function.update_self]
  have hr2 : r i2 = y := by dsimp [r]; rw [Function.update_self]
  have hrS : ∀ j, pbPMF r S j = pbPMF q S j := fun j => by
    apply pbPMF_congr_set'
    intro a ha
    have ha2 : a ≠ i2 := (Finset.mem_erase.mp ha).1
    have ha1 : a ≠ i1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha)).1
    dsimp [r]; rw [Function.update_of_ne ha2, Function.update_of_ne ha1]
  have hcard : (insert i1 (insert i2 S)).card = n := by
    rw [← huniv, Finset.card_univ, Fintype.card_fin]
  have hrange : Finset.range (n + 1) = Finset.range ((insert i1 (insert i2 S)).card + 1) := by
    rw [hcard]
  unfold pbE
  rw [hrange, huniv]
  rw [pbES_insert f r (insert i2 S) i1 hi1_ins]
  rw [pbES_insert f r S i2 hi2S, pbES_insert (fun j => f (j + 1)) r S i2 hi2S]
  simp only [hr1, hr2, hrS]
  dsimp [E0, E1, E2]
  set s0 := ∑ j ∈ Finset.range (S.card + 1), f j * pbPMF q S j
  set s1 := ∑ j ∈ Finset.range (S.card + 1), f (j + 1) * pbPMF q S j
  set s2 := ∑ j ∈ Finset.range (S.card + 1), f (j + 2) * pbPMF q S j
  have hE1 : ∑ j ∈ Finset.range (S.card + 1), (f (j + 1) - f j) * pbPMF q S j = s1 - s0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, s1, s0]
  have hE2 : ∑ j ∈ Finset.range (S.card + 1),
      (f (j + 2) + f j - 2 * f (j + 1)) * pbPMF q S j = s2 + s0 - 2 * s1 := by
    have h1 : ∀ j, (f (j + 2) + f j - 2 * f (j + 1)) * pbPMF q S j =
        f (j + 2) * pbPMF q S j + f j * pbPMF q S j - 2 * (f (j + 1) * pbPMF q S j) := by
      intro j; ring
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, s0, s1, s2]
  rw [hE1, hE2]
  ring

private lemma UT_diff1 (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    UT k (j + 1) - UT k j = if j < k then 1 / (k : ℝ) else 0 := by
  unfold UT
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  by_cases hjk : j < k
  · rw [if_pos hjk]
    have h1 : ((j + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 := by
      rw [div_le_one hk_pos]; exact_mod_cast hjk
    have h0 : (j : ℝ) / (k : ℝ) ≤ 1 := by
      rw [div_le_one hk_pos]; exact_mod_cast le_of_lt hjk
    rw [min_eq_right h1, min_eq_right h0]
    push_cast; field_simp [ne_of_gt hk_pos]; ring
  · rw [if_neg hjk]
    have h1 : 1 ≤ ((j + 1 : ℕ) : ℝ) / (k : ℝ) := by
      rw [one_le_div hk_pos]; exact_mod_cast (by omega : k ≤ j + 1)
    have h0 : 1 ≤ (j : ℝ) / (k : ℝ) := by
      rw [one_le_div hk_pos]; exact_mod_cast (not_lt.mp hjk)
    rw [min_eq_left h1, min_eq_left h0, sub_self]

private lemma UT_diff2 (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    UT k (j + 2) + UT k j - 2 * UT k (j + 1) = if j = k - 1 then -(1 / (k : ℝ)) else 0 := by
  have h1 := UT_diff1 k hk (j + 1)
  have h0 := UT_diff1 k hk j
  have hid : UT k (j + 2) + UT k j - 2 * UT k (j + 1) =
      (UT k (j + 2) - UT k (j + 1)) - (UT k (j + 1) - UT k j) := by ring
  rw [hid, h1, h0]
  by_cases heq : j = k - 1
  · rw [if_pos heq, if_neg (by omega : ¬ j + 1 < k), if_pos (by omega : j < k)]; ring
  · rw [if_neg heq]
    by_cases hjk : j < k
    · rw [if_pos (by omega : j + 1 < k), if_pos hjk]; ring
    · rw [if_neg (by omega : ¬ j + 1 < k), if_neg hjk]; ring

private lemma AR_diff1 (k : ℕ) (j : ℕ) :
    AR k (j + 1) - AR k j =
      if j + 1 < k then 0 else -((k : ℝ) / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))) := by
  unfold AR
  by_cases h : j + 1 < k
  · rw [if_pos h]
    have h1 : 1 ≤ (k : ℝ) / (((j + 1 : ℕ) : ℝ) + 1) := by
      rw [one_le_div (by positivity)]; push_cast; exact_mod_cast (by omega : j + 2 ≤ k)
    have h0 : 1 ≤ (k : ℝ) / ((j : ℝ) + 1) := by
      rw [one_le_div (by positivity)]; exact_mod_cast (by omega : j + 1 ≤ k)
    rw [min_eq_left h1, min_eq_left h0, sub_self]
  · rw [if_neg h]
    have h1 : (k : ℝ) / (((j + 1 : ℕ) : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; exact_mod_cast (by omega : k ≤ j + 2)
    have h0 : (k : ℝ) / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (by omega : k ≤ j + 1)
    rw [min_eq_right h1, min_eq_right h0]
    have hp1 : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hp2 : ((j : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp [hp1, hp2]
    ring

private lemma AR_diff2 (k : ℕ) (j : ℕ) :
    AR k (j + 2) + AR k j - 2 * AR k (j + 1) =
      if j + 2 < k then 0
      else if j + 2 = k then -(1 / ((k + 1 : ℕ) : ℝ))
      else 2 * (k : ℝ) / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) := by
  have h1 := AR_diff1 k (j + 1)
  have h0 := AR_diff1 k j
  have hid : AR k (j + 2) + AR k j - 2 * AR k (j + 1) =
      (AR k (j + 2) - AR k (j + 1)) - (AR k (j + 1) - AR k j) := by ring
  rw [hid, h1, h0]
  by_cases hlt : j + 2 < k
  · rw [if_pos hlt, if_pos hlt, if_pos (by omega : j + 1 < k)]; ring
  · rw [if_neg hlt]
    by_cases heq : j + 2 = k
    · rw [if_pos heq, if_neg (by omega : ¬ j + 2 < k), if_pos (by omega : j + 1 < k)]
      have hkj1 : j + 1 + 1 = k := by omega
      have hkj2 : j + 1 + 2 = k + 1 := by omega
      rw [hkj1, hkj2]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hk_ne, hk1_ne]; ring
    · rw [if_neg heq, if_neg (by omega : ¬ j + 2 < k), if_neg (by omega : ¬ j + 1 < k)]
      have hp1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hp2 : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hp3 : ((j + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      have heq2 : j + 1 + 1 = j + 2 := by omega
      have heq3 : j + 1 + 2 = j + 3 := by omega
      rw [heq2, heq3]
      push_cast at hp1 hp2 hp3 ⊢
      field_simp [hp1, hp2, hp3]
      ring

private lemma continuous_pbE {n : ℕ} (f : ℕ → ℝ) :
    Continuous (fun q : Fin n → ℝ => pbE f q) := by
  unfold pbE pbPMF pbWeight
  refine continuous_finsetSum _ fun j _ => Continuous.mul continuous_const ?_
  refine continuous_finsetSum _ fun A _ => Continuous.mul ?_ ?_
  · exact continuous_finsetProd _ fun i _ => continuous_apply i
  · exact continuous_finsetProd _ fun i _ => continuous_const.sub (continuous_apply i)

private lemma pbPMF_const_eq (n : ℕ) (r : ℝ) (j : ℕ) :
    pbPMF (fun _ : Fin n => r) Finset.univ j =
      (Nat.choose n j : ℝ) * r ^ j * (1 - r) ^ (n - j) := by
  unfold pbPMF pbWeight
  have hterm : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
      (∏ _i ∈ A, r) * (∏ _i ∈ Finset.univ \ A, (1 - r)) = r ^ j * (1 - r) ^ (n - j) := by
    intro A hA
    rw [Finset.mem_powersetCard] at hA
    rw [Finset.prod_const, Finset.prod_const, hA.2, Finset.card_sdiff_of_subset (Finset.subset_univ A),
      Finset.card_univ, Fintype.card_fin, hA.2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma log_concave_cross' (h : ℕ → ℝ) (hnn : ∀ j, 0 ≤ h j)
    (hord : Set.OrdConnected {j : ℕ | 0 < h j})
    (hlc : ∀ j, h j * h (j + 2) ≤ h (j + 1) ^ 2) :
    ∀ i j : ℕ, i ≤ j → h i * h (j + 1) ≤ h (i + 1) * h j := by
  intro i j hij
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi0; linarith
  | succ j ih =>
    by_cases heq : i = j + 1
    · subst heq; linarith
    · have hij' : i ≤ j := by omega
      by_cases hj1 : h (j + 1) = 0
      · have hzero : h i = 0 ∨ h (j + 2) = 0 := by
          by_contra hc; push Not at hc
          have hi_pos : 0 < h i := lt_of_le_of_ne (hnn i) (Ne.symm hc.1)
          have hj2_pos : 0 < h (j + 2) := lt_of_le_of_ne (hnn (j + 2)) (Ne.symm hc.2)
          have hmem : j + 1 ∈ {k : ℕ | 0 < h k} :=
            hord.out hi_pos hj2_pos ⟨by omega, by omega⟩
          simp only [Set.mem_ofPred_eq] at hmem
          linarith
        rcases hzero with h0 | h0
        · rw [h0, zero_mul]; exact mul_nonneg (hnn _) (hnn _)
        · rw [h0, mul_zero]; exact mul_nonneg (hnn _) (hnn _)
      · have hj1_pos : 0 < h (j + 1) := lt_of_le_of_ne (hnn (j + 1)) (Ne.symm hj1)
        by_cases hj0 : h j = 0
        · have hi0 : h i = 0 := by
            by_contra hc
            have hi_pos : 0 < h i := lt_of_le_of_ne (hnn i) (Ne.symm hc)
            have hmem : j ∈ {k : ℕ | 0 < h k} :=
              hord.out hi_pos hj1_pos ⟨hij', Nat.le_succ j⟩
            simp only [Set.mem_ofPred_eq] at hmem
            linarith
          rw [hi0, zero_mul]; exact mul_nonneg (hnn _) (hnn _)
        · have hj0_pos : 0 < h j := lt_of_le_of_ne (hnn j) (Ne.symm hj0)
          have hih := ih hij'
          have hlcj := hlc j
          have hmul : (h i * h (j + 1)) * (h j * h (j + 2)) ≤
              (h (i + 1) * h j) * h (j + 1) ^ 2 :=
            mul_le_mul hih hlcj (mul_nonneg (hnn _) (hnn _)) (mul_nonneg (hnn _) (hnn _))
          have hpos : 0 < h j * h (j + 1) := mul_pos hj0_pos hj1_pos
          nlinarith

theorem solution (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n) (φ : ℝ) (hφ0 : 0 < φ) (hφ1 : φ < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ pbE (UT k) (fun _ : Fin n => r) = φ ∧
      ∀ q : Fin n → ℝ, (∀ i, 0 ≤ q i ∧ q i ≤ 1) → pbE (UT k) q = φ →
        pbE (AR k) (fun _ : Fin n => r) ≤ pbE (AR k) q := by
  classical
  -- Step 1: Existence of a constant feasible point r0 ∈ (0, 1) with E[AR_k(Bin(n, r0))] < 1
  set g : ℝ → ℝ := fun r => pbE (UT k) (fun _ : Fin n => r)
  have hg_cont : Continuous g :=
    (continuous_pbE (UT k)).comp (continuous_pi fun _ => continuous_id)
  have hg0 : g 0 = 0 := by
    dsimp [g, pbE]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        UT k j * pbPMF (fun _ : Fin n => (0 : ℝ)) Finset.univ j = 0 := by
      intro j _
      rw [pbPMF_const_eq]
      cases j with
      | zero => simp [UT]
      | succ j => simp [zero_pow (Nat.succ_ne_zero j)]
    exact Finset.sum_eq_zero hterm
  have hg1 : g 1 = 1 := by
    dsimp [g, pbE]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        UT k j * pbPMF (fun _ : Fin n => (1 : ℝ)) Finset.univ j =
          if j = n then 1 else 0 := by
      intro j hj
      rw [pbPMF_const_eq]
      by_cases hjn : j = n
      · rw [hjn]
        have h1 : 1 ≤ (n : ℝ) / (k : ℝ) := by
          rw [one_le_div (by positivity)]; exact_mod_cast le_of_lt hkn
        simp [UT, min_eq_left h1]
      · have hlt : j < n := by
          have := Finset.mem_range.mp hj; omega
        rw [if_neg hjn, sub_self, zero_pow (by omega : n - j ≠ 0)]
        ring
    rw [Finset.sum_congr rfl hterm]
    simp
  have hφ_mem : φ ∈ Set.Icc (g 0) (g 1) := by rw [hg0, hg1]; exact ⟨le_of_lt hφ0, le_of_lt hφ1⟩
  rcases intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hg_cont.continuousOn hφ_mem with
    ⟨r0, ⟨hr00, hr01⟩, hgr0⟩
  have hr0_pos : 0 < r0 := by
    by_contra h
    have hr0z : r0 = 0 := le_antisymm (not_lt.mp h) hr00
    rw [hr0z, hg0] at hgr0; linarith
  have hr0_lt1 : r0 < 1 := by
    by_contra h
    have hr0o : r0 = 1 := le_antisymm hr01 (not_lt.mp h)
    rw [hr0o, hg1] at hgr0; linarith
  -- Show pbE (AR k) (fun _ => r0) < 1
  have hAR_r0_lt : pbE (AR k) (fun _ : Fin n => r0) < 1 := by
    have hsum1 : ∑ j ∈ Finset.range (n + 1),
        pbPMF (fun _ : Fin n => r0) Finset.univ j = 1 := by
      simpa [Finset.card_univ, Fintype.card_fin] using
        pbPMF_sum_eq_one' (fun _ : Fin n => r0) Finset.univ
    unfold pbE
    rw [← hsum1]
    apply Finset.sum_lt_sum
    · intro j _
      have hnn := pbPMF_nonneg' (fun _ : Fin n => r0) Finset.univ (fun _ _ => ⟨hr00, hr01⟩) j
      have hle : AR k j ≤ 1 := min_le_left _ _
      nlinarith
    · refine ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), ?_⟩
      have hpmf_pos : 0 < pbPMF (fun _ : Fin n => r0) Finset.univ n := by
        rw [pbPMF_const_eq, Nat.choose_self, Nat.sub_self]; simp; positivity
      have hAR_lt : AR k n < 1 := by
        unfold AR
        apply min_lt_of_right_lt
        rw [div_lt_one (by positivity)]
        exact_mod_cast (by omega : k < n + 1)
      nlinarith
  -- Step 2: Compactness gives a global minimizer qs of pbE (AR k) on the feasible set K
  set K : Set (Fin n → ℝ) := {q | (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧ pbE (UT k) q = φ}
  have hK_ne : K.Nonempty := ⟨fun _ => r0, fun _ => ⟨hr00, hr01⟩, hgr0⟩
  have hK_compact : IsCompact K := by
    have hcube : IsCompact (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hclosed : IsClosed {q : Fin n → ℝ | pbE (UT k) q = φ} :=
      isClosed_eq (continuous_pbE (UT k)) continuous_const
    have hEq : K = (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1) ∩
        {q : Fin n → ℝ | pbE (UT k) q = φ} := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies,
        Set.mem_ofPred_eq, K]
    rw [hEq]
    exact hcube.inter_right hclosed
  rcases hK_compact.exists_isMinOn hK_ne (continuous_pbE (AR k)).continuousOn with
    ⟨qs, hqsK, hqs_min⟩
  have hAR_qs_lt : pbE (AR k) qs < 1 := lt_of_le_of_lt (hqs_min ⟨fun _ => ⟨hr00, hr01⟩, hgr0⟩) hAR_r0_lt
  -- Step 3: Show all coordinates of qs are equal
  have hall_eq : ∀ i1 i2 : Fin n, qs i1 = qs i2 := by
    intro i1 i2
    by_contra hne_val
    have hne : i1 ≠ i2 := fun h => hne_val (congrArg qs h)
    set S : Finset (Fin n) := (Finset.univ.erase i1).erase i2
    have hScard : S.card = n - 2 := by
      have hi1_in : i1 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i1
      have hi2_in : i2 ∈ (Finset.univ : Finset (Fin n)).erase i1 :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i2⟩
      rw [Finset.card_erase_of_mem hi2_in, Finset.card_erase_of_mem hi1_in,
        Finset.card_univ, Fintype.card_fin]
      omega
    have hScard1 : S.card + 1 = n - 1 := by omega
    -- Equiv between Fin (n - 2) and S so we can invoke lemma_13
    have hcard_sub : Fintype.card {a : Fin n // a ∈ S} = n - 2 := by
      rw [Fintype.card_coe, hScard]
    let e : Fin (n - 2) ≃ {a : Fin n // a ∈ S} := (Fintype.equivFinOfCardEq hcard_sub).symm
    set qsub : Fin (n - 2) → ℝ := fun c => qs (e c).1
    have hqsub_mem : ∀ c, 0 ≤ qsub c ∧ qsub c ≤ 1 := fun c => hqsK.1 (e c).1
    have hh_eq : ∀ j, pbPMF qsub Finset.univ j = pbPMF qs S j := fun j =>
      pbPMF_equiv qs S e j
    set h : ℕ → ℝ := fun j => pbPMF qsub Finset.univ j
    set H : ℕ → ℝ := fun j => pbCDF qsub Finset.univ j
    have hh_nn : ∀ j, 0 ≤ h j := fun j =>
      pbPMF_nonneg' qsub Finset.univ (fun c _ => hqsub_mem c) j
    have hh_zero : ∀ j, n - 2 < j → h j = 0 := fun j hj => by
      dsimp [h]; rw [hh_eq j]; exact pbPMF_eq_zero_of_lt qs S (by omega)
    have hh_sum1 : ∑ j ∈ Finset.range (n - 1), h j = 1 := by
      have := pbPMF_sum_eq_one' qs S
      rw [hScard1] at this
      simpa [h, hh_eq] using this
    have hh_eq' : ∀ j, pbPMF qs S j = h j := fun j => (hh_eq j).symm
    -- Apply lemma_13 to qsub
    have hl13 := lemma_13 qsub hqsub_mem
    have hord : Set.OrdConnected {j : ℕ | 0 < h j} := hl13.1
    have hlc : ∀ j, h j * h (j + 2) ≤ h (j + 1) ^ 2 ∧
        (0 < h (j + 1) → h j * h (j + 2) < h (j + 1) ^ 2) := hl13.2.1
    have hhaz : ∀ j, H j * h (j + 1) ≤ H (j + 1) * h j := hl13.2.2.2
    -- Two-variable optimization coefficients
    set A0 : ℝ := ∑ j ∈ Finset.range (S.card + 1), UT k j * pbPMF qs S j
    set A1 : ℝ := ∑ j ∈ Finset.range (S.card + 1), (UT k (j + 1) - UT k j) * pbPMF qs S j
    set A2 : ℝ := ∑ j ∈ Finset.range (S.card + 1),
      (UT k (j + 2) + UT k j - 2 * UT k (j + 1)) * pbPMF qs S j
    set B0 : ℝ := ∑ j ∈ Finset.range (S.card + 1), AR k j * pbPMF qs S j
    set B1 : ℝ := ∑ j ∈ Finset.range (S.card + 1), (AR k (j + 1) - AR k j) * pbPMF qs S j
    set B2 : ℝ := ∑ j ∈ Finset.range (S.card + 1),
      (AR k (j + 2) + AR k j - 2 * AR k (j + 1)) * pbPMF qs S j
    have hUT_two := pbE_two_var (UT k) qs i1 i2 hne
    have hAR_two := pbE_two_var (AR k) qs i1 i2 hne
    have hself : Function.update (Function.update qs i1 (qs i1)) i2 (qs i2) = qs := by simp
    have hfeas_qs : feasible37 A0 A1 A2 φ (qs i1) (qs i2) := by
      refine ⟨?_, (hqsK.1 i1).1, (hqsK.1 i1).2, (hqsK.1 i2).1, (hqsK.1 i2).2⟩
      have h1 := hUT_two (qs i1) (qs i2)
      rw [hself, hqsK.2] at h1
      exact h1.symm
    have hnot_subopt : ¬ suboptimal37 A0 A1 A2 B0 B1 B2 φ (qs i1) (qs i2) := by
      rintro ⟨p1', p2', hf', hlt'⟩
      set q' := Function.update (Function.update qs i1 p1') i2 p2'
      have hq'K : q' ∈ K := by
        refine ⟨fun i => ?_, ?_⟩
        · by_cases hi2 : i = i2
          · subst hi2; simp [q', hf'.2.2.2.1, hf'.2.2.2.2]
          · dsimp [q']; rw [Function.update_of_ne hi2]
            by_cases hi1 : i = i1
            · subst hi1; simp [hf'.2.1, hf'.2.2.1]
            · rw [Function.update_of_ne hi1]; exact hqsK.1 i
        · rw [hUT_two p1' p2']; exact hf'.1
      have hobj_q' : pbE (AR k) q' = objective37 B0 B1 B2 p1' p2' := hAR_two p1' p2'
      have hobj_qs : pbE (AR k) qs = objective37 B0 B1 B2 (qs i1) (qs i2) := by
        have := hAR_two (qs i1) (qs i2); rw [hself] at this; exact this
      have hle : pbE (AR k) qs ≤ pbE (AR k) q' := hqs_min hq'K
      linarith
    -- Compute A1 = H (k - 1) / k and A2 = -h (k - 1) / k
    have hA1_eq : A1 = H (k - 1) / (k : ℝ) := by
      dsimp [A1, H, pbCDF, h]
      rw [hScard1]
      have h1 : ∑ j ∈ Finset.range (n - 1), (UT k (j + 1) - UT k j) * pbPMF qs S j =
          ∑ j ∈ Finset.range (n - 1), if j < k then (1 / (k : ℝ)) * h j else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [UT_diff1 k hk j, hh_eq' j]
        split_ifs <;> ring
      rw [h1, ← Finset.sum_filter]
      have hfilt : (Finset.range (n - 1)).filter (fun j => j < k) = Finset.range k := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, ← Finset.mul_sum, show (k - 1) + 1 = k by omega]
      ring
    have hA2_eq : A2 = -(h (k - 1) / (k : ℝ)) := by
      dsimp [A2, h]
      rw [hScard1]
      have h1 : ∑ j ∈ Finset.range (n - 1),
            (UT k (j + 2) + UT k j - 2 * UT k (j + 1)) * pbPMF qs S j =
          ∑ j ∈ Finset.range (n - 1), if j = k - 1 then -(1 / (k : ℝ)) * h j else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [UT_diff2 k hk j, hh_eq' j]
        split_ifs <;> ring
      rw [h1, Finset.sum_ite_eq']
      rw [if_pos (Finset.mem_range.mpr (by omega))]
      ring
    -- Apply lemma_12
    have hl12 := lemma_12 A0 A1 A2 B0 B1 B2 φ ⟨qs i1, qs i2, hfeas_qs⟩
    by_cases hA2 : A2 = 0
    · -- Case 1: A2 = 0, so h (k - 1) = 0
      have hhk1 : h (k - 1) = 0 := by
        rw [hA2_eq] at hA2
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have : h (k - 1) / (k : ℝ) = 0 := by linarith
        exact (div_eq_zero_iff.mp this).resolve_right hk_ne
      -- By interval support, either all j ≤ k - 1 have h j = 0, or all j ≥ k - 1 have h j = 0
      have hsplit : (∀ j ≤ k - 1, h j = 0) ∨ (∀ j, k - 1 ≤ j → h j = 0) := by
        by_contra hc; push Not at hc
        rcases hc with ⟨⟨j1, hj1, hne1⟩, ⟨j2, hj2, hne2⟩⟩
        have hp1 : 0 < h j1 := lt_of_le_of_ne (hh_nn j1) (Ne.symm hne1)
        have hp2 : 0 < h j2 := lt_of_le_of_ne (hh_nn j2) (Ne.symm hne2)
        have hmem : k - 1 ∈ {j : ℕ | 0 < h j} := hord.out hp1 hp2 ⟨hj1, hj2⟩
        simp only [Set.mem_ofPred_eq] at hmem
        linarith
      rcases hsplit with hlow | hhigh
      · -- If h j = 0 for all j ≤ k - 1, then pbE (UT k) qs = 1, contradicting φ < 1
        have hA1z : A1 = 0 := by
          rw [hA1_eq]
          have hHz : H (k - 1) = 0 := by
            dsimp [H, pbCDF]
            exact Finset.sum_eq_zero fun j hj => hlow j (by have := Finset.mem_range.mp hj; omega)
          rw [hHz, zero_div]
        have hA0_one : A0 = 1 := by
          dsimp [A0]
          rw [hScard1, ← hh_sum1]
          apply Finset.sum_congr rfl
          intro j _
          rw [hh_eq' j]
          by_cases hjk : j ≤ k - 1
          · rw [hlow j hjk]; ring
          · have h1 : 1 ≤ (j : ℝ) / (k : ℝ) := by
              rw [one_le_div (by positivity)]; exact_mod_cast (by omega : k ≤ j)
            simp [UT, min_eq_left h1]
        have hphi1 : φ = 1 := by
          have := hfeas_qs.1
          rw [hA0_one, hA1z, hA2] at this
          linarith
        linarith
      · -- h j = 0 for all j ≥ k - 1
        have hk2 : 2 ≤ k := by
          by_contra hk1
          have hk_eq : k = 1 := by omega
          have hall0 : ∀ j, h j = 0 := fun j => hhigh j (by omega)
          have hsum0 : ∑ j ∈ Finset.range (n - 1), h j = 0 :=
            Finset.sum_eq_zero fun j _ => hall0 j
          linarith [hh_sum1]
        have hH_one : H (k - 1) = 1 := by
          dsimp [H, pbCDF]
          rw [show k - 1 + 1 = k by omega, ← hh_sum1]
          have h1 := Finset.sum_range_add_sum_Ico h (by omega : k ≤ n - 1)
          have h2 : ∑ j ∈ Finset.Ico k (n - 1), h j = 0 :=
            Finset.sum_eq_zero fun j hj => hhigh j (by have := (Finset.mem_Ico.mp hj).1; omega)
          linarith
        have hA1_ne : A1 ≠ 0 := by
          rw [hA1_eq, hH_one]
          exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        have hB2_eq : B2 = -(h (k - 2) / ((k + 1 : ℕ) : ℝ)) := by
          dsimp [B2]
          rw [hScard1]
          have h1 : ∑ j ∈ Finset.range (n - 1),
                (AR k (j + 2) + AR k j - 2 * AR k (j + 1)) * pbPMF qs S j =
              ∑ j ∈ Finset.range (n - 1),
                if j = k - 2 then -(1 / ((k + 1 : ℕ) : ℝ)) * h j else 0 := by
            apply Finset.sum_congr rfl
            intro j _
            rw [AR_diff2 k j, hh_eq' j]
            by_cases hlt : j + 2 < k
            · rw [if_pos hlt, if_neg (by omega : j ≠ k - 2)]; ring
            · rw [if_neg hlt]
              by_cases heq : j + 2 = k
              · rw [if_pos heq, if_pos (by omega : j = k - 2)]
              · rw [if_neg heq, if_neg (by omega : j ≠ k - 2), hhigh j (by omega)]; ring
          rw [h1, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
          ring
        by_cases hB2_neg : B2 < 0
        · exact hnot_subopt (hl12.2.1 hA2 hA1_ne hB2_neg (qs i1) (qs i2) hfeas_qs hne_val)
        · -- B2 ≥ 0 implies h (k - 2) = 0, so D ≤ k - 1 a.s., so pbE (AR k) qs = 1, contradiction
          have hhk2 : h (k - 2) = 0 := by
            have hnn := hh_nn (k - 2)
            have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            rw [hB2_eq] at hB2_neg
            have hle : h (k - 2) / ((k + 1 : ℕ) : ℝ) ≤ 0 := by linarith
            have : h (k - 2) ≤ 0 := by
              have := mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hpos)
              rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
            exact le_antisymm this hnn
          have hhigh2 : ∀ j, k - 2 ≤ j → h j = 0 := by
            intro j hj
            by_cases heq : j = k - 2
            · rw [heq]; exact hhk2
            · exact hhigh j (by omega)
          have hB0_one : B0 = 1 := by
            dsimp [B0]
            rw [hScard1, ← hh_sum1]
            apply Finset.sum_congr rfl
            intro j _
            rw [hh_eq' j]
            by_cases hj : k - 2 ≤ j
            · rw [hhigh2 j hj]; ring
            · have h1 : 1 ≤ (k : ℝ) / ((j : ℝ) + 1) := by
                rw [one_le_div (by positivity)]; exact_mod_cast (by omega : j + 1 ≤ k)
              simp [AR, min_eq_left h1]
          have hB1_zero : B1 = 0 := by
            dsimp [B1]
            rw [hScard1]
            apply Finset.sum_eq_zero
            intro j _
            rw [AR_diff1 k j, hh_eq' j]
            by_cases hlt : j + 1 < k
            · rw [if_pos hlt]; ring
            · rw [if_neg hlt, hhigh2 j (by omega)]; ring
          have hB2_zero : B2 = 0 := by rw [hB2_eq, hhk2, zero_div, neg_zero]
          have hAR_one : pbE (AR k) qs = 1 := by
            have hAR_eq : pbE (AR k) qs = B0 + B1 * (qs i1 + qs i2) + B2 * (qs i1 * qs i2) := by
              have := hAR_two (qs i1) (qs i2)
              rw [hself] at this
              exact this
            rw [hB0_one, hB1_zero, hB2_zero] at hAR_eq
            linarith
          linarith [hAR_qs_lt]
    · -- Case 2: A2 ≠ 0, so h (k - 1) > 0
      have hhk1_pos : 0 < h (k - 1) := by
        have hnn := hh_nn (k - 1)
        refine lt_of_le_of_ne hnn ?_
        intro h0
        apply hA2
        rw [hA2_eq, ← h0, zero_div, neg_zero]
      have hH_ge : h (k - 1) ≤ H (k - 1) := by
        dsimp [H, pbCDF]
        rw [Finset.sum_range_succ]
        have : 0 ≤ ∑ j ∈ Finset.range (k - 1), h j := Finset.sum_nonneg fun j _ => hh_nn j
        linarith
      have hH_pos : 0 < H (k - 1) := lt_of_lt_of_le hhk1_pos hH_ge
      have hR_eq : A1 / A2 = -(H (k - 1) / h (k - 1)) := by
        rw [hA1_eq, hA2_eq]
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hh_ne : h (k - 1) ≠ 0 := ne_of_gt hhk1_pos
        field_simp [hk_ne, hh_ne]
      have hR_le : A1 / A2 ≤ -1 := by
        rw [hR_eq]
        have : 1 ≤ H (k - 1) / h (k - 1) := (one_le_div hhk1_pos).mpr hH_ge
        linarith
      -- Show B1 - B2 * A1 / A2 < 0
      have hC1_neg : B1 - B2 * A1 / A2 < 0 := by
        have hrew : B1 - B2 * A1 / A2 = B1 + B2 * (H (k - 1) / h (k - 1)) := by
          rw [mul_div_assoc, hR_eq]; ring
        rw [hrew]
        by_cases hk1 : k = 1
        · -- Subcase k = 1: H 0 = h 0, so B1 + B2 = E[AR 1 (D^- + 2) - AR 1 (D^- + 1)] < 0
          have hH0 : H (k - 1) = h (k - 1) := by
            subst hk1; simp [H, pbCDF]; rfl
          rw [hH0, div_self (ne_of_gt hhk1_pos), mul_one]
          have hsum_eq : B1 + B2 =
              ∑ j ∈ Finset.range (S.card + 1), (AR k (j + 2) - AR k (j + 1)) * h j := by
            dsimp [B1, B2]
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro j _; rw [hh_eq' j]; ring
          rw [hsum_eq]
          have hlt0 : ∑ j ∈ Finset.range (S.card + 1), (AR k (j + 2) - AR k (j + 1)) * h j <
              ∑ _j ∈ Finset.range (S.card + 1), (0 : ℝ) := by
            apply Finset.sum_lt_sum
            · intro j _
              rw [AR_diff1 k (j + 1), if_neg (by omega : ¬ j + 1 + 1 < k)]
              have hpos : 0 < (k : ℝ) / (((j + 1 + 1 : ℕ) : ℝ) * ((j + 1 + 2 : ℕ) : ℝ)) := by
                positivity
              have := hh_nn j
              nlinarith
            · refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
              rw [AR_diff1 k 1, if_neg (by omega : ¬ 1 + 1 < k)]
              have hpos : 0 < (k : ℝ) / (((1 + 1 : ℕ) : ℝ) * ((1 + 2 : ℕ) : ℝ)) := by positivity
              have hh0 : 0 < h 0 := by simpa [hk1] using hhk1_pos
              nlinarith
          simpa using hlt0
        · -- Subcase k ≥ 2
          have hk2 : 2 ≤ k := by omega
          set C : ℕ → ℝ := fun j =>
            (k : ℝ) * ((k + 1 : ℕ) : ℝ) / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))
          have hC_pos : ∀ j, 0 < C j := fun j => by dsimp [C]; positivity
          have hC_k1 : C (k - 1) = 1 := by
            dsimp [C]
            have h1 : k - 1 + 1 = k := by omega
            have h2 : k - 1 + 2 = k + 1 := by omega
            rw [h1, h2]
            have : (k : ℝ) * ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            exact div_self this
          have hC_diff : ∀ j, C j - C (j + 1) =
              2 * (k : ℝ) * ((k + 1 : ℕ) : ℝ) /
                (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) := by
            intro j
            dsimp [C]
            have hp1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hp2 : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            have hp3 : ((j + 3 : ℕ) : ℝ) ≠ 0 := by positivity
            have h1 : j + 1 + 1 = j + 2 := by omega
            have h2 : j + 1 + 2 = j + 3 := by omega
            rw [h1, h2]
            push_cast at hp1 hp2 hp3 ⊢
            field_simp [hp1, hp2, hp3]
            ring
          have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hB1_mul : ((k + 1 : ℕ) : ℝ) * B1 =
              - ∑ j ∈ Finset.Ico (k - 1) (n - 1), C j * h j := by
            dsimp [B1]
            rw [hScard1, Finset.mul_sum]
            have hrew1 : ∑ j ∈ Finset.range (n - 1),
                  ((k + 1 : ℕ) : ℝ) * ((AR k (j + 1) - AR k j) * pbPMF qs S j) =
                ∑ j ∈ Finset.range (n - 1), if k - 1 ≤ j then -(C j * h j) else 0 := by
              apply Finset.sum_congr rfl
              intro j _
              rw [AR_diff1 k j, hh_eq' j]
              by_cases hlt : j + 1 < k
              · rw [if_pos hlt, if_neg (by omega : ¬ k - 1 ≤ j)]; ring
              · rw [if_neg hlt, if_pos (by omega : k - 1 ≤ j)]
                dsimp [C]; ring
            rw [hrew1, ← Finset.sum_filter, Finset.sum_neg_distrib]
            congr 1
            have hfilt : (Finset.range (n - 1)).filter (fun j => k - 1 ≤ j) =
                Finset.Ico (k - 1) (n - 1) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
            rw [hfilt]
          have hB2_mul : ((k + 1 : ℕ) : ℝ) * B2 =
              - h (k - 2) + ∑ j ∈ Finset.Ico (k - 1) (n - 1), (C j - C (j + 1)) * h j := by
            dsimp [B2]
            rw [hScard1, Finset.mul_sum]
            have hsplit_sum :
                ∑ j ∈ Finset.range (n - 1),
                  ((k + 1 : ℕ) : ℝ) * ((AR k (j + 2) + AR k j - 2 * AR k (j + 1)) * pbPMF qs S j) =
                (∑ j ∈ Finset.range (n - 1), if j = k - 2 then -h j else 0) +
                (∑ j ∈ Finset.range (n - 1),
                  if k - 1 ≤ j then (C j - C (j + 1)) * h j else 0) := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro j _
              rw [AR_diff2 k j, hh_eq' j]
              by_cases hlt : j + 2 < k
              · rw [if_pos hlt, if_neg (by omega : j ≠ k - 2), if_neg (by omega : ¬ k - 1 ≤ j)]
                ring
              · rw [if_neg hlt]
                by_cases heq : j + 2 = k
                · rw [if_pos heq, if_pos (by omega : j = k - 2), if_neg (by omega : ¬ k - 1 ≤ j)]
                  field_simp [ne_of_gt hk1_pos]; ring
                · rw [if_neg heq, if_neg (by omega : j ≠ k - 2), if_pos (by omega : k - 1 ≤ j),
                    hC_diff j]
                  ring
            rw [hsplit_sum, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega)),
              ← Finset.sum_filter]
            have hfilt : (Finset.range (n - 1)).filter (fun j => k - 1 ≤ j) =
                Finset.Ico (k - 1) (n - 1) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
            rw [hfilt]
          -- Combine into the single sum over Ico (k - 1) n
          have hH_rec : H (k - 1) = H (k - 2) + h (k - 1) := by
            dsimp [H, pbCDF]
            have : k - 1 = (k - 2) + 1 := by omega
            rw [this, Finset.sum_range_succ]
          have hS1_ext : ∑ j ∈ Finset.Ico (k - 1) (n - 1), C j * h j =
              ∑ j ∈ Finset.Ico (k - 1) n, C j * h j := by
            have hsub : Finset.Ico (k - 1) n = insert (n - 1) (Finset.Ico (k - 1) (n - 1)) := by
              ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hsub, Finset.sum_insert (by simp [Finset.mem_Ico])]
            rw [hh_zero (n - 1) (by omega), mul_zero, zero_add]
          have hS2_shift : h (k - 2) + ∑ j ∈ Finset.Ico (k - 1) (n - 1), C (j + 1) * h j =
              ∑ j ∈ Finset.Ico (k - 1) n, C j * h (j - 1) := by
            have h1 : ∑ j ∈ Finset.Ico (k - 1) n, C j * h (j - 1) =
                C (k - 1) * h (k - 2) + ∑ j ∈ Finset.Ico k n, C j * h (j - 1) := by
              have hsub : Finset.Ico (k - 1) n = insert (k - 1) (Finset.Ico k n) := by
                ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              rw [hsub, Finset.sum_insert (by simp [Finset.mem_Ico]; omega)]
              have : k - 1 - 1 = k - 2 := by omega
              rw [this]
            rw [h1, hC_k1, one_mul]
            congr 1
            refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
            · intro a _ b _ hab; omega
            · intro j hj
              refine ⟨j - 1, ?_, by have := (Finset.mem_Ico.mp hj).1; omega⟩
              simp only [Finset.mem_Ico] at hj ⊢; omega
            · intro j _; simp
          have hcomb : ((k + 1 : ℕ) : ℝ) * h (k - 1) * (B1 + B2 * (H (k - 1) / h (k - 1))) =
              ∑ j ∈ Finset.Ico (k - 1) n, (H (k - 2) * h j - H (k - 1) * h (j - 1)) * C j := by
            have hh_ne : h (k - 1) ≠ 0 := ne_of_gt hhk1_pos
            have hstep1 : ((k + 1 : ℕ) : ℝ) * h (k - 1) * (B1 + B2 * (H (k - 1) / h (k - 1))) =
                h (k - 1) * (((k + 1 : ℕ) : ℝ) * B1) + H (k - 1) * (((k + 1 : ℕ) : ℝ) * B2) := by
              field_simp [hh_ne]
            rw [hstep1, hB1_mul, hB2_mul]
            have hsub_sum : ∑ j ∈ Finset.Ico (k - 1) (n - 1), (C j - C (j + 1)) * h j =
                ∑ j ∈ Finset.Ico (k - 1) (n - 1), C j * h j -
                ∑ j ∈ Finset.Ico (k - 1) (n - 1), C (j + 1) * h j := by
              simp only [sub_mul, Finset.sum_sub_distrib]
            rw [hsub_sum]
            have hstep2 :
                h (k - 1) * (-∑ j ∈ Finset.Ico (k - 1) (n - 1), C j * h j) +
                H (k - 1) * (-h (k - 2) +
                  (∑ j ∈ Finset.Ico (k - 1) (n - 1), C j * h j -
                   ∑ j ∈ Finset.Ico (k - 1) (n - 1), C (j + 1) * h j)) =
                H (k - 2) * (∑ j ∈ Finset.Ico (k - 1) (n - 1), C j * h j) -
                H (k - 1) * (h (k - 2) + ∑ j ∈ Finset.Ico (k - 1) (n - 1), C (j + 1) * h j) := by
              rw [hH_rec]; ring
            rw [hstep2, hS1_ext, hS2_shift, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro j _; ring
          -- Show every term in the sum is ≤ 0 and the j = k term is < 0
          have hcross := log_concave_cross' h hh_nn hord (fun j => (hlc j).1)
          have hhaz_k2 : H (k - 2) * h (k - 1) ≤ H (k - 1) * h (k - 2) := by
            have := hhaz (k - 2)
            rwa [show k - 2 + 1 = k - 1 by omega] at this
          have hsum_neg :
              ∑ j ∈ Finset.Ico (k - 1) n, (H (k - 2) * h j - H (k - 1) * h (j - 1)) * C j <
              ∑ _j ∈ Finset.Ico (k - 1) n, (0 : ℝ) := by
            apply Finset.sum_lt_sum
            · intro j hj
              have hjk : k - 1 ≤ j := (Finset.mem_Ico.mp hj).1
              have hle : H (k - 2) * h j ≤ H (k - 1) * h (j - 1) := by
                by_cases heq : j = k - 1
                · rw [heq, show k - 1 - 1 = k - 2 by omega]; exact hhaz_k2
                · have hcr : h (k - 2) * h j ≤ h (k - 1) * h (j - 1) := by
                    have := hcross (k - 2) (j - 1) (by omega)
                    rwa [show k - 2 + 1 = k - 1 by omega, show j - 1 + 1 = j by omega] at this
                  have h1 : H (k - 2) * h (k - 1) * h j ≤ H (k - 1) * h (k - 2) * h j :=
                    mul_le_mul_of_nonneg_right hhaz_k2 (hh_nn j)
                  have h2 : H (k - 1) * (h (k - 2) * h j) ≤ H (k - 1) * (h (k - 1) * h (j - 1)) :=
                    mul_le_mul_of_nonneg_left hcr (le_of_lt hH_pos)
                  have h3 : h (k - 1) * (H (k - 2) * h j) ≤ h (k - 1) * (H (k - 1) * h (j - 1)) := by
                    calc h (k - 1) * (H (k - 2) * h j)
                        = H (k - 2) * h (k - 1) * h j := by ring
                      _ ≤ H (k - 1) * h (k - 2) * h j := h1
                      _ = H (k - 1) * (h (k - 2) * h j) := by ring
                      _ ≤ H (k - 1) * (h (k - 1) * h (j - 1)) := h2
                      _ = h (k - 1) * (H (k - 1) * h (j - 1)) := by ring
                  exact le_of_mul_le_mul_left h3 hhk1_pos
              exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (le_of_lt (hC_pos j))
            · refine ⟨k, Finset.mem_Ico.mpr ⟨by omega, hkn⟩, ?_⟩
              have hslc : h (k - 2) * h k < h (k - 1) ^ 2 := by
                have := (hlc (k - 2)).2 (by rwa [show k - 2 + 1 = k - 1 by omega])
                rwa [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] at this
              have h1 : H (k - 2) * h (k - 1) * h k ≤ H (k - 1) * h (k - 2) * h k :=
                mul_le_mul_of_nonneg_right hhaz_k2 (hh_nn k)
              have h2 : H (k - 1) * (h (k - 2) * h k) < H (k - 1) * h (k - 1) ^ 2 :=
                mul_lt_mul_of_pos_left hslc hH_pos
              have h3 : h (k - 1) * (H (k - 2) * h k) < h (k - 1) * (H (k - 1) * h (k - 1)) := by
                calc h (k - 1) * (H (k - 2) * h k)
                    = H (k - 2) * h (k - 1) * h k := by ring
                  _ ≤ H (k - 1) * h (k - 2) * h k := h1
                  _ = H (k - 1) * (h (k - 2) * h k) := by ring
                  _ < H (k - 1) * h (k - 1) ^ 2 := h2
                  _ = h (k - 1) * (H (k - 1) * h (k - 1)) := by ring
              have hlt : H (k - 2) * h k < H (k - 1) * h (k - 1) :=
                lt_of_mul_lt_mul_left h3 (le_of_lt hhk1_pos)
              exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (hC_pos k)
          simp only [Finset.sum_const_zero] at hsum_neg
          rw [← hcomb] at hsum_neg
          have hfac_pos : 0 < ((k + 1 : ℕ) : ℝ) * h (k - 1) := mul_pos hk1_pos hhk1_pos
          exact (mul_neg_iff.mp hsum_neg).resolve_right (fun hc => not_lt_of_ge (le_of_lt hfac_pos) hc.1) |>.2
      exact hnot_subopt (hl12.2.2 hA2 hR_le hC1_neg (qs i1) (qs i2) hfeas_qs hne_val)
  -- Step 4: Extract the common value r = qs ⟨0, _⟩
  let i0 : Fin n := ⟨0, by omega⟩
  have hqs_const : qs = fun _ : Fin n => qs i0 := funext fun i => hall_eq i i0
  refine ⟨qs i0, (hqsK.1 i0).1, (hqsK.1 i0).2, ?_, ?_⟩
  · rw [← hqs_const]; exact hqsK.2
  · intro q hq hqU
    rw [← hqs_const]
    exact hqs_min ⟨hq, hqU⟩
