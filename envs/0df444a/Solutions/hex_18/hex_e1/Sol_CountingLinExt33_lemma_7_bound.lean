-- Prove2me | solution 1 for CountingLinExt33.lemma_7_bound
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T09:25:13.836939+00:00
-- url     : https://prove2.me/submissions/dca7eb41-37d7-43f6-ab9b-abb86083a251

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main
open CountingLinExt33

private theorem mem_maxElems_iff {n : ℕ} (P : PartialOrder (Fin n))
    {I : Finset (Fin n)} {x : Fin n} :
    x ∈ maxElems P I ↔ x ∈ I ∧ ∀ y ∈ I, ¬ P.lt x y := by
  classical
  simp [maxElems]

private theorem mem_ideal_of_maxElems_eq {n : ℕ} (P : PartialOrder (Fin n))
    {S I J : Finset (Fin n)} (hI : IdealOn P S I) (hJ : IdealOn P S J)
    (hmax : maxElems P I = maxElems P J) {x : Fin n} (hx : x ∈ I) : x ∈ J := by
  obtain ⟨y, hxy, hy⟩ := @Finset.exists_le_maximal (Fin n) P.toPreorder x I hx
  have hym : y ∈ maxElems P I := (mem_maxElems_iff P).2 ⟨hy.1, by
    intro z hz hyz
    exact (@not_le_of_gt _ P.toPreorder _ _ hyz)
      (hy.2 hz (@le_of_lt _ P.toPreorder _ _ hyz))⟩
  rw [hmax] at hym
  have hyJ := ((mem_maxElems_iff P).1 hym).1
  rcases @lt_or_eq_of_le _ P x y hxy with hlt | rfl
  · exact hJ.2 y hyJ x (hI.1 hx) hlt
  · exact hyJ

private theorem star_count {n : ℕ} (P : PartialOrder (Fin n))
    (S : Finset (Fin n)) (hS : IsStarBlock (comparability P) S) :
    idealCount P S ≤ 2 ^ (S.card - 1) + 1 := by
  classical
  obtain ⟨_, _, c, hc, hstar⟩ := hS
  let W := insert ({c} : Finset (Fin n)) (S.erase c).powerset
  have hcard : idealCount P S ≤ W.card := by
    unfold idealCount
    apply Finset.card_le_card_of_injOn (maxElems P)
    · intro I hI
      have hI' := (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      change maxElems P I ∈ insert ({c} : Finset (Fin n)) (S.erase c).powerset
      apply Finset.mem_insert.mpr
      by_cases hci : c ∈ maxElems P I
      · left
        apply Finset.Subset.antisymm
        · intro v hv
          have hvm := (mem_maxElems_iff P).1 hv
          have hcm := (mem_maxElems_iff P).1 hci
          have hvc : v = c := by
            by_contra hne
            rcases hstar v (hI'.1 hvm.1) hne with hcv | hvc
            · exact hcm.2 v hvm.1 hcv
            · exact hvm.2 c hcm.1 hvc
          simpa using hvc
        · intro v hv
          obtain rfl : v = c := Finset.mem_singleton.mp hv
          exact hci
      · right
        apply Finset.mem_powerset.mpr
        intro v hv
        apply Finset.mem_erase.mpr
        exact ⟨fun heq => hci (heq ▸ hv), hI'.1 ((mem_maxElems_iff P).1 hv).1⟩
    · intro I hI J hJ hIJ
      have hI' := (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      have hJ' := (Finset.mem_filter.mp (Finset.mem_coe.mp hJ)).2
      exact Finset.Subset.antisymm
        (fun _ hx => mem_ideal_of_maxElems_eq P hI' hJ' hIJ hx)
        (fun _ hx => mem_ideal_of_maxElems_eq P hJ' hI' hIJ.symm hx)
  refine hcard.trans ?_
  rw [← Finset.card_erase_of_mem hc, ← Finset.card_powerset]
  exact Finset.card_insert_le ({c} : Finset (Fin n)) (S.erase c).powerset

private theorem star_numerical_bound (k q : ℕ) (hk₀ : 2 ≤ k) (hk₁ : k ≤ 6)
    (hq : q ≤ 2 ^ (k - 1) + 1) : (q : ℝ) ≤ (33 : ℝ) ^ ((k : ℝ) / 6) := by
  have hfinite : (2 ^ (k - 1) + 1 : ℕ) ^ 6 ≤ 33 ^ k := by
    interval_cases k <;> decide
  have hpow : q ^ 6 ≤ 33 ^ k := (Nat.pow_le_pow_left hq 6).trans hfinite
  have hreal : (q : ℝ) ^ (6 : ℕ) ≤ (33 : ℝ) ^ k := by exact_mod_cast hpow
  have hroot := Real.rpow_le_rpow (by positivity : 0 ≤ (q : ℝ) ^ (6 : ℕ))
    hreal (by norm_num : 0 ≤ (1 / 6 : ℝ))
  rw [← Real.rpow_natCast (q : ℝ) 6, ← Real.rpow_natCast (33 : ℝ) k,
    ← Real.rpow_mul (by positivity : 0 ≤ (q : ℝ)),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 33)] at hroot
  norm_num at hroot
  simpa only [div_eq_mul_inv, one_mul] using hroot

theorem solution (n : ℕ) (P : PartialOrder (Fin n)) (C : Finset (Fin n))
    (blocks : Finset (Finset (Fin n)))
    (hblocks : IsStarPartition (comparability P) C blocks) :
    (∀ S ∈ blocks, idealCount P S ≤ 2 ^ (S.card - 1) + 1) ∧
    (∀ S ∈ blocks, (idealCount P S : ℝ) ≤ (33 : ℝ) ^ ((S.card : ℝ) / 6)) ∧
    (blockIdealProduct P blocks : ℝ) ≤ (33 : ℝ) ^ ((C.card : ℝ) / 6) := by
  have hcount : ∀ S ∈ blocks, idealCount P S ≤ 2 ^ (S.card - 1) + 1 :=
    fun S hS => star_count P S (hblocks.1 S hS)
  have hbound : ∀ S ∈ blocks, (idealCount P S : ℝ) ≤ (33 : ℝ) ^ ((S.card : ℝ) / 6) :=
    fun S hS => star_numerical_bound S.card (idealCount P S)
      (hblocks.1 S hS).1 (hblocks.1 S hS).2.1 (hcount S hS)
  refine ⟨hcount, hbound, ?_⟩
  have hcard : C.card = ∑ S ∈ blocks, S.card := by
    rw [← hblocks.2.2]
    exact Finset.card_biUnion (t := id) (fun _ hS _ hT hne =>
      hblocks.2.1 _ (Finset.mem_coe.mp hS) _ (Finset.mem_coe.mp hT) hne)
  have hsum : (C.card : ℝ) / 6 = ∑ S ∈ blocks, (S.card : ℝ) / 6 := by
    rw [hcard, Nat.cast_sum, Finset.sum_div]
  rw [blockIdealProduct, Nat.cast_prod, hsum, Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 33)]
  exact Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) hbound
