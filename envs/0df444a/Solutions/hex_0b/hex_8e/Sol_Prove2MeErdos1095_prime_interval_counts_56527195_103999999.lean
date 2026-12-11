-- Prove2me | solution 1 for Prove2MeErdos1095.prime_interval_counts_56527195_103999999
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T19:49:17.085539+00:00
-- url     : https://prove2.me/submissions/2e3d0214-6563-4643-8dce-73c45ec9ea4a

import Mathlib

set_option linter.all false
set_option Elab.async false

private def progressionBits (step : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, count =>
    let half := count / 2
    let low := progressionBits step fuel half
    let even := low ||| (low <<< (step * half))
    if count % 2 = 0 then even else even ||| (1 <<< (step * (count - 1)))

private lemma shift_mem (lo : ℕ) (a : ℕ → Prop) (i : ℕ) :
    (lo ≤ i ∧ a (i - lo)) ↔ ∃ j, a j ∧ i = lo + j := by
  constructor
  · rintro ⟨hle, ha⟩
    exact ⟨i - lo, ha, by omega⟩
  · rintro ⟨j, ha, rfl⟩
    exact ⟨by omega, by simpa using ha⟩

private lemma progressionBits_get (step fuel count i : ℕ) (hc : count < 2 ^ fuel) :
    (progressionBits step fuel count).testBit i = true ↔ ∃ j < count, i = step * j := by
  induction fuel generalizing count i with
  | zero =>
    have hn : count = 0 := by simpa using hc
    simp [progressionBits, hn]
  | succ fuel ih =>
    have hhalf : count / 2 < 2 ^ fuel := by rw [pow_succ] at hc; omega
    have hlow : (progressionBits step fuel (count / 2)).testBit i = true ↔
        ∃ j < count / 2, i = step * j := ih _ _ hhalf
    have hhigh : ((progressionBits step fuel (count / 2)) <<< (step * (count / 2))).testBit i = true ↔
        ∃ j < count / 2, i = step * (count / 2 + j) := by
      rw [Nat.testBit_shiftLeft]
      simp only [Bool.and_eq_true, decide_eq_true_eq, ih _ _ hhalf]
      constructor
      · rintro ⟨hl, j, hj, he⟩
        exact ⟨j, hj, by rw [Nat.mul_add]; omega⟩
      · rintro ⟨j, hj, he⟩
        rw [Nat.mul_add] at he
        exact ⟨by omega, j, hj, by omega⟩
    have heven : ((progressionBits step fuel (count / 2)) |||
        ((progressionBits step fuel (count / 2)) <<< (step * (count / 2)))).testBit i = true ↔
        ∃ j < 2 * (count / 2), i = step * j := by
      rw [Nat.testBit_lor, Bool.or_eq_true, hlow, hhigh]
      constructor
      · rintro (⟨j, hj, he⟩ | ⟨j, hj, he⟩)
        · exact ⟨j, by omega, he⟩
        · exact ⟨count / 2 + j, by omega, he⟩
      · rintro ⟨j, hj, he⟩
        by_cases hl : j < count / 2
        · exact Or.inl ⟨j, hl, he⟩
        · exact Or.inr ⟨j - count / 2, by omega, by rwa [Nat.add_sub_of_le (by omega)]⟩
    by_cases hz : count % 2 = 0
    · rw [progressionBits, if_pos hz, heven]
      rw [show 2 * (count / 2) = count by omega]
    · have hs : count % 2 = 1 := by omega
      have hon : ((1 : ℕ) <<< (step * (count - 1))).testBit i = true ↔ i = step * (count - 1) := by
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
        simp [eq_comm]
      rw [progressionBits, if_neg hz, Nat.testBit_lor, Bool.or_eq_true, hon, heven]
      have hlast : 2 * (count / 2) = count - 1 := by omega
      rw [hlast]
      constructor
      · rintro (⟨j, hj, he⟩ | h)
        · exact ⟨j, by omega, he⟩
        · exact ⟨count - 1, by omega, h⟩
      · rintro ⟨j, hj, he⟩
        by_cases h : j < count - 1
        · exact Or.inl ⟨j, h, he⟩
        · have hj' : j = count - 1 := by omega
          exact Or.inr (hj' ▸ he)


private def columnDigits (f : ℕ → Bool) : ℕ → List ℕ
  | 0 => []
  | n + 1 => (if f 0 then 1 else 0) :: columnDigits (fun j => f (j + 1)) n

private lemma columnDigits_length (f : ℕ → Bool) (n : ℕ) : (columnDigits f n).length = n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp [columnDigits, ih]

private lemma columnDigits_sum (f : ℕ → Bool) (n : ℕ) :
    (columnDigits f n).sum = ∑ j ∈ Finset.range n, if f j then 1 else 0 := by
  induction n generalizing f with
  | zero => simp [columnDigits]
  | succ n ih =>
    rw [columnDigits, List.sum_cons, ih, Finset.sum_range_succ', Nat.add_comm]

private lemma columnDigits_sum_le (f : ℕ → Bool) (n : ℕ) : (columnDigits f n).sum ≤ n := by
  rw [columnDigits_sum]
  calc
    _ ≤ ∑ _j ∈ Finset.range n, 1 := Finset.sum_le_sum (fun j _ => by split <;> omega)
    _ = n := by simp

private lemma columnDigits_testBit (w n i : ℕ) (hw : 0 < w) (f : ℕ → Bool) :
    (Nat.ofDigits (2 ^ w : ℕ) (columnDigits f n)).testBit i = true ↔
      ∃ j < n, i = w * j ∧ f j = true := by
  induction n generalizing f i with
  | zero => simp [columnDigits, Nat.ofDigits]
  | succ n ih =>
    have hbase : 1 < (2 : ℕ) ^ w := one_lt_pow₀ (by decide) (by omega)
    have hbottom : (if f 0 then 1 else 0) < (2 : ℕ) ^ w := by split <;> omega
    rw [columnDigits, Nat.ofDigits_cons, Nat.add_comm, Nat.testBit_two_pow_mul_add _ hbottom]
    by_cases hi : i < w
    · rw [if_pos hi]
      have hb : (if f 0 then 1 else 0 : ℕ).testBit i = true ↔ (i = 0 ∧ f 0 = true) := by
        cases hf : f 0
        · simp [hf]
        · rw [if_pos (by simp [hf]), ← Nat.pow_zero 2, Nat.testBit_two_pow]
          simp [hf, eq_comm]
      rw [hb]
      constructor
      · rintro ⟨rfl, hf⟩
        exact ⟨0, by omega, by simp, hf⟩
      · rintro ⟨j, _, he, hj⟩
        have hz : j = 0 := by
          by_contra hn
          have hge := Nat.mul_le_mul_left w (show 1 ≤ j by omega)
          rw [Nat.mul_one, ← he] at hge
          omega
        subst j
        simpa using And.intro he hj
    · rw [if_neg hi, ih]
      constructor
      · rintro ⟨j, hj, he, hb⟩
        refine ⟨j + 1, by omega, ?_, hb⟩
        rw [Nat.mul_succ]
        omega
      · rintro ⟨j, hj, he, hb⟩
        cases j with
        | zero => simp at he; omega
        | succ j =>
          rw [Nat.mul_succ] at he
          exact ⟨j, by omega, by omega, hb⟩

private def laneCount (x w n lane fuel : ℕ) : ℕ :=
  (((x >>> lane) &&& progressionBits w fuel n) % ((2 : ℕ) ^ w - 1))

private lemma laneCount_spec (x w n lane fuel : ℕ) (hw : 0 < w)
    (hn : n < 2 ^ fuel) (hwcount : n < 2 ^ w - 1) :
    laneCount x w n lane fuel = ∑ j ∈ Finset.range n, if x.testBit (lane + w * j) then 1 else 0 := by
  have hmask : ((x >>> lane) &&& progressionBits w fuel n) =
      Nat.ofDigits (2 ^ w : ℕ) (columnDigits (fun j => x.testBit (lane + w * j)) n) := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_land, Bool.and_eq_true, progressionBits_get _ _ _ _ hn,
      columnDigits_testBit _ _ _ hw, Nat.testBit_shiftRight]
    constructor
    · rintro ⟨hx, j, hj, rfl⟩
      exact ⟨j, hj, rfl, hx⟩
    · rintro ⟨j, hj, rfl, hx⟩
      exact ⟨hx, j, hj, rfl⟩
  rw [laneCount, hmask]
  have hbase : (2 : ℕ) ^ w - 1 > 0 := by omega
  have hmod : (2 : ℕ) ^ w % (2 ^ w - 1) = 1 % (2 ^ w - 1) := by
    conv_lhs => rw [show (2 : ℕ) ^ w = 1 + (2 ^ w - 1) by omega]
    simp
  rw [← columnDigits_sum]
  let ds := columnDigits (fun j => x.testBit (lane + w * j)) n
  change Nat.ofDigits (2 ^ w : ℕ) ds % (2 ^ w - 1) = ds.sum
  have hm := Nat.ofDigits_modEq' (2 ^ w) 1 (2 ^ w - 1) hmod ds
  rwa [Nat.ModEq, Nat.ofDigits_one, Nat.mod_eq_of_lt ((columnDigits_sum_le _ _).trans_lt hwcount)] at hm

private lemma sum_bitGrid (f : ℕ → ℕ) (w n : ℕ) :
    (∑ lane ∈ Finset.range w, ∑ j ∈ Finset.range n, f (lane + w * j)) =
      ∑ i ∈ Finset.range (w * n), f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ (n := n), Finset.sum_add_distrib, ih, Nat.mul_succ]
    rw [Finset.sum_range_add]
    congr 1
    exact Finset.sum_congr rfl (by intro i _; rw [Nat.add_comm])

private def bitCount (x len width fuel : ℕ) : ℕ :=
  let count := (len + width - 1) / width
  let masked := x &&& (2 ^ len - 1)
  ((List.range width).map fun lane => laneCount masked width count lane fuel).sum

private lemma bitCount_spec (x len width fuel : ℕ) (hw : 0 < width)
    (hfuel : (len + width - 1) / width < 2 ^ fuel)
    (hwidth : (len + width - 1) / width < 2 ^ width - 1) :
    bitCount x len width fuel = ∑ i ∈ Finset.range len, if x.testBit i then 1 else 0 := by
  let masked := x &&& (2 ^ len - 1)
  let count := (len + width - 1) / width
  have hc : len ≤ width * count := by
    change len ≤ _ * ((len + width - 1) / width)
    have hle := (Nat.mod_lt (len + width - 1) hw)
    have he := Nat.mod_add_div (len + width - 1) width
    omega
  unfold bitCount
  change ((List.range width).map fun lane => laneCount masked width count lane fuel).sum = _
  rw [← List.sum_toFinset _ (List.nodup_range (n := width)), List.toFinset_range]
  simp_rw [laneCount_spec masked width count _ fuel hw hfuel hwidth]
  rw [sum_bitGrid (fun i => if masked.testBit i then 1 else 0) width count]
  have ht (i : ℕ) : masked.testBit i = (x.testBit i && decide (i < len)) := by
    simp only [masked, Nat.testBit_land, Nat.testBit_two_pow_sub_one]
  simp only [ht]
  trans ∑ i ∈ Finset.range len, if (x.testBit i && decide (i < len)) = true then 1 else 0
  · symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr hc)
    intro i _ hi
    have hni : ¬i < len := fun h => hi (Finset.mem_range.mpr h)
    simp [hni]
  · exact Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_range.mp hi])


private def geometricBits (step count : ℕ) : ℕ :=
  (2 ^ (step * count) - 1) / (2 ^ step - 1)

private lemma geometricBits_get (step count i : ℕ) (hstep : 0 < step) :
    (geometricBits step count).testBit i = true ↔ ∃ j < count, i = step * j := by
  have hbase : 2 ≤ (2 : ℕ) ^ step := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hstep.ne'
  have hd (n : ℕ) : Nat.ofDigits (2 ^ step : ℕ) (columnDigits (fun _ => true) n) =
      ∑ j ∈ Finset.range n, (2 ^ step : ℕ) ^ j := by
    induction n with
    | zero => simp [columnDigits]
    | succ n ih =>
      rw [columnDigits, Nat.ofDigits_cons, ih, Finset.sum_range_succ']
      simp only [if_true, pow_zero, pow_succ', ← Finset.mul_sum, Nat.add_comm]
  rw [geometricBits, pow_mul, ← Nat.geomSum_eq hbase, ← hd, columnDigits_testBit _ _ _ hstep]
  simp

private def ceilDiv (a d : ℕ) : ℕ := (a + (d - 1)) / d

private lemma lt_ceilDiv_iff {a d j : ℕ} (hd : 0 < d) :
    j < ceilDiv a d ↔ d * j < a := by
  unfold ceilDiv
  rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hd, Nat.succ_mul, Nat.mul_comm j d]
  omega

private lemma ceilDiv_le_iff {a d j : ℕ} (hd : 0 < d) :
    ceilDiv a d ≤ j ↔ a ≤ d * j := by
  rw [← not_lt, lt_ceilDiv_iff hd, not_lt]

private def markKernel (lo len d : ℕ) : ℕ :=
  let base := d * d / 2
  let start := base + d * ceilDiv (lo - base) d - lo
  let count := ceilDiv (len - start) d
  geometricBits d count <<< start

private lemma markKernel_spec (lo len d i : ℕ) (hd : 0 < d) (hi : i < len)
    (hlen : len < 2 ^ 27) :
    (markKernel lo len d).testBit i = true ↔ ∃ j, lo + i = d * d / 2 + d * j := by
  let base := d * d / 2
  let shift := ceilDiv (lo - base) d
  let first := base + d * shift
  let start := first - lo
  let count := ceilDiv (len - start) d
  have hfirst : lo ≤ first := by
    have hneed := (ceilDiv_le_iff (a := lo - base) hd).1 (le_refl shift)
    dsimp [first]
    omega
  have hlen' : count ≤ len := by
    apply (ceilDiv_le_iff hd).2
    have hm := Nat.mul_le_mul_right len (show 1 ≤ d by omega)
    simp at hm
    omega
  change (geometricBits d count <<< start).testBit i = true ↔ _
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    geometricBits_get _ _ _ hd]
  change (_ ↔ ∃ j, lo + i = base + d * j)
  constructor
  · rintro ⟨hsi, j, _, he⟩
    exact ⟨shift + j, by rw [Nat.mul_add]; dsimp [start, first] at *; omega⟩
  · rintro ⟨j, he⟩
    have hshift : shift ≤ j := (ceilDiv_le_iff hd).2 (by omega)
    have hdj : d * shift ≤ d * j := Nat.mul_le_mul_left d hshift
    have he' : d * (j - shift) = d * j - d * shift := Nat.mul_sub_left_distrib _ _ _
    refine ⟨by dsimp [start, first]; omega, j - shift, ?_, ?_⟩
    · apply (lt_ceilDiv_iff hd).2
      rw [he']
      dsimp [start, first]
      omega
    · rw [he']
      dsimp [start, first]
      omega

private def compositeKernel (lo len : ℕ) (trial : List ℕ) : ℕ :=
  trial.foldl (fun mask d => mask ||| markKernel lo len d) 0

private lemma compositeKernel_spec (lo len : ℕ) (trial : List ℕ) (i : ℕ)
    (hd : ∀ d ∈ trial, 0 < d) (hi : i < len) (hlen : len < 2 ^ 27) :
    (compositeKernel lo len trial).testBit i = true ↔ ∃ d ∈ trial, ∃ j, lo + i = d * d / 2 + d * j := by
  have go (mask : ℕ) (xs : List ℕ) (hp : ∀ d ∈ xs, 0 < d) :
      (xs.foldl (fun mask d => mask ||| markKernel lo len d) mask).testBit i = true ↔
        mask.testBit i = true ∨ ∃ d ∈ xs, ∃ j, lo + i = d * d / 2 + d * j := by
    induction xs generalizing mask with
    | nil => simp
    | cons d xs ih =>
      simp only [List.foldl_cons, ih _ (fun p hp' => hp p (by simp [hp'])), Nat.testBit_lor,
        Bool.or_eq_true, markKernel_spec _ _ _ _ (hp d (by simp)) hi hlen, List.mem_cons,
        or_and_right, exists_or, exists_eq_left, or_assoc]
  simp [compositeKernel, go _ _ hd]

private def sieveKernel (lo len : ℕ) (trial : List ℕ) : ℕ :=
  let candidates := (2 ^ len - 1) ^^^ (if lo = 0 then 1 else 0)
  candidates ^^^ compositeKernel lo len trial

private lemma oddIndexFactor (d t : ℕ) (hd : 0 < d) (ho : d % 2 = 1) :
    (∃ j, t = d * d / 2 + d * j) ↔ d * d ≤ 2 * t + 1 ∧ d ∣ 2 * t + 1 := by
  have hindex (j : ℕ) : d * d / 2 + d * j = (d * (d + 2 * j)) / 2 := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc]
    omega
  constructor
  · rintro ⟨j, hj⟩
    rw [hindex] at hj
    have he : d * (d + 2 * j) % 2 = 1 := Nat.odd_mul_odd ho (by omega)
    have heq : d * (d + 2 * j) = 2 * t + 1 := by omega
    rw [← heq]
    exact ⟨Nat.mul_le_mul_left _ (Nat.le_add_right _ _), dvd_mul_right _ _⟩
  · rintro ⟨hle, v, hv⟩
    rw [hv] at hle
    have hvd : d ≤ v := Nat.le_of_mul_le_mul_left hle hd
    have hpodd : d * v % 2 = 1 := by omega
    rw [Nat.mul_mod, ho, Nat.one_mul, Nat.mod_mod] at hpodd
    have hj : v = d + 2 * ((v - d) / 2) := by omega
    refine ⟨(v - d) / 2, ?_⟩
    rw [hindex, ← hj, ← hv]
    omega

private lemma sieveKernel_spec (lo len : ℕ) (trial : List ℕ) (i : ℕ)
    (htrial : ∀ d ∈ trial, 3 ≤ d ∧ d % 2 = 1)
    (hcover : ∀ d, d.Prime → d ≠ 2 → d * d ≤ 2 * (lo + i) + 1 → d ∈ trial)
    (hi : i < len) (hlen : len < 2 ^ 27) :
    (sieveKernel lo len trial).testBit i = true ↔ (2 * (lo + i) + 1).Prime := by
  have hcomp : (compositeKernel lo len trial).testBit i = true ↔
      ∃ d ∈ trial, d * d ≤ 2 * (lo + i) + 1 ∧ d ∣ 2 * (lo + i) + 1 := by
    rw [compositeKernel_spec _ _ _ _ (fun d hm => by have := (htrial d hm).1; omega) hi hlen]
    exact exists_congr fun d => and_congr_right fun hm =>
      oddIndexFactor d (lo + i) (by have := (htrial d hm).1; omega) (htrial d hm).2
  have hprime_iff : (2 * (lo + i) + 1).Prime ↔
      0 < lo + i ∧ (compositeKernel lo len trial).testBit i = false := by
    rw [← Bool.not_eq_true, hcomp]
    constructor
    · intro hp
      refine ⟨by have := hp.two_le; omega, ?_⟩
      rintro ⟨d, hm, hsq, hdiv⟩
      have hd := (htrial d hm).1
      rcases (Nat.dvd_prime hp).1 hdiv with he | he
      · omega
      · rw [← he] at hsq
        have := Nat.mul_le_mul_right d (show 2 ≤ d by omega)
        omega
    · rintro ⟨hp, hnone⟩
      by_contra hn
      let d := (2 * (lo + i) + 1).minFac
      have hdp : d.Prime := Nat.minFac_prime (by omega)
      have hdvd : d ∣ 2 * (lo + i) + 1 := Nat.minFac_dvd _
      have hd2 : d ≠ 2 := by
        intro he
        rw [he, Nat.dvd_iff_mod_eq_zero] at hdvd
        omega
      have hsq : d * d ≤ 2 * (lo + i) + 1 :=
        (Nat.le_div_iff_mul_le hdp.pos).mp (Nat.minFac_le_div (by omega) hn)
      exact hnone ⟨d, hcover d hdp hd2 hsq, hsq, hdvd⟩
  rw [hprime_iff, sieveKernel, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi]
  have hspecial : (if lo = 0 then 1 else 0 : ℕ).testBit i = decide (lo + i = 0) := by
    by_cases hl : lo = 0
    · subst lo
      simp only [if_true, Nat.zero_add]
      rw [← Nat.pow_zero 2, Nat.testBit_two_pow]
      congr 1
      exact propext eq_comm
    · have hh : lo + i ≠ 0 := by omega
      simp [hl, hh]
  rw [hspecial]
  by_cases hz : lo + i = 0
  · have hno : (compositeKernel lo len trial).testBit i = false := by
      rw [← Bool.not_eq_true, hcomp]
      rintro ⟨d, hd, hs, _⟩
      have hp := (htrial d hd).1
      have hm := Nat.mul_le_mul_right d (show 1 ≤ d by omega)
      simp at hm
      omega
    simp [hi, hz, hno]
  · have hz' : 0 < lo + i := by omega
    rw [decide_eq_false hz]
    cases h : (compositeKernel lo len trial).testBit i <;> simp [hz']

private def indexBits (xs : List ℕ) : ℕ :=
  xs.foldl (fun bits i => bits ||| (1 <<< (i + 1))) 0

private lemma indexBits_get (xs : List ℕ) (i : ℕ) :
    (indexBits xs).testBit i = true ↔ ∃ j ∈ xs, i = j + 1 := by
  have go (xs : List ℕ) (bits : ℕ) :
      (xs.foldl (fun bits j => bits ||| (1 <<< (j + 1))) bits).testBit i = true ↔
        bits.testBit i = true ∨ ∃ j ∈ xs, i = j + 1 := by
    induction xs generalizing bits with
    | nil => simp
    | cons j xs ih =>
      rw [List.foldl_cons, ih]
      simp only [Nat.testBit_lor, Bool.or_eq_true, Nat.one_shiftLeft,
        Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons, or_and_right, exists_or, exists_eq_left,
        or_assoc, eq_comm (a := j + 1)]
  simp [indexBits, go]

private def trialSmall : List ℕ :=
  (List.range 102).filter (fun d => decide (3 ≤ d ∧ d % 2 = 1 ∧ d.Prime))

private lemma trialSmall_sound (d : ℕ) (hd : d ∈ trialSmall) : 3 ≤ d ∧ d % 2 = 1 := by
  simp [trialSmall] at hd
  omega

private lemma trialSmall_cover (i d : ℕ) (hi : i < 5100) (hp : d.Prime) (hn : d ≠ 2)
    (hs : d * d ≤ 2 * i + 1) : d ∈ trialSmall := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hn)
  have hlt : d < 102 := by
    by_contra! h
    have hk := Nat.mul_le_mul h h
    omega
  simp [trialSmall, hp, hlt, hodd, show 3 ≤ d by have := hp.two_le; omega]

-- Larger trial primes are represented by the index j for the odd number 2*(j+1)+1.
-- The list is checked against the small sieve by the kernel.
private def trialIndexPart0 : List ℕ := [0, 1, 2, 4, 5, 7, 8, 10, 13, 14, 17, 19, 20, 22, 25, 28, 29, 32, 34, 35, 38, 40, 43, 47, 49, 50, 52, 53, 55, 62, 64, 67, 68, 73, 74, 77, 80, 82, 85, 88, 89, 94, 95, 97, 98, 104, 110, 112, 113, 115, 118, 119, 124, 127, 130, 133, 134, 137, 139, 140, 145, 152, 154, 155, 157, 164, 167, 172, 173, 175, 178, 182, 185, 188, 190, 193, 197, 199, 203, 208, 209, 214, 215, 218, 220, 223, 227, 229, 230, 232, 238, 242, 244, 248, 250, 253, 259, 260, 269, 272, 277, 280, 283, 284, 287, 292, 295, 298, 299, 302, 305, 307, 308, 314, 319, 320, 322, 325, 328, 329]
private def trialIndexPart120 : List ℕ := [335, 337, 340, 344, 349, 353, 358, 362, 365, 368, 370, 374, 377, 379, 383, 385, 392, 397, 403, 404, 409, 410, 412, 413, 418, 425, 427, 428, 430, 437, 439, 440, 442, 452, 454, 458, 463, 467, 469, 472, 475, 482, 484, 487, 490, 494, 497, 503, 505, 508, 509, 514, 515, 518, 523, 524, 529, 530, 533, 542, 544, 545, 547, 550, 553, 557, 560, 563, 574, 575, 580, 584, 589, 592, 595, 599, 605, 607, 610, 613, 614, 617, 623, 628, 637, 638, 640, 643, 644, 647, 649, 650, 652, 658, 659, 662, 679, 682, 685, 689, 698, 703, 710, 712, 713, 715, 718, 722, 724, 725, 728, 734, 739, 740, 742, 743, 745, 748, 754, 760]
private def trialIndexPart240 : List ℕ := [764, 770, 773, 775, 778, 782, 784, 788, 790, 797, 799, 802, 803, 805, 808, 809, 812, 817, 827, 830, 832, 833, 845, 847, 848, 853, 859, 860, 865, 869, 872, 875, 878, 887, 890, 892, 893, 899, 904, 910, 914, 922, 929, 932, 934, 935, 937, 938, 943, 949, 952, 955, 964, 965, 973, 974, 985, 988, 992, 995, 997, 998, 1000, 1004, 1007, 1012, 1013, 1018, 1025, 1030, 1033, 1039, 1040, 1042, 1043, 1048, 1054, 1055, 1063, 1064, 1067, 1069, 1070, 1075, 1079, 1088, 1100, 1102, 1105, 1109, 1117, 1118, 1120, 1124, 1132, 1133, 1135, 1139, 1142, 1145, 1147, 1153, 1154, 1165, 1168, 1169, 1172, 1174, 1177, 1184, 1187, 1189, 1190, 1193, 1195, 1198, 1204, 1207, 1210, 1217]
private def trialIndexPart360 : List ℕ := [1219, 1222, 1228, 1232, 1235, 1237, 1250, 1259, 1264, 1268, 1270, 1273, 1274, 1277, 1288, 1294, 1295, 1303, 1307, 1309, 1315, 1322, 1327, 1328, 1330, 1334, 1337, 1340, 1342, 1343, 1345, 1348, 1352, 1354, 1355, 1358, 1363, 1364, 1369, 1373, 1375, 1382, 1387, 1393, 1394, 1397, 1399, 1400, 1408, 1415, 1417, 1420, 1424, 1427, 1429, 1438, 1442, 1447, 1450, 1453, 1457, 1462, 1468, 1475, 1477, 1480, 1483, 1484, 1498, 1499, 1504, 1508, 1510, 1517, 1519, 1523, 1529, 1532, 1538, 1540, 1543, 1553, 1558, 1559, 1567, 1580, 1582, 1583, 1589, 1592, 1594, 1600, 1603, 1607, 1609, 1613, 1624, 1625, 1627, 1628, 1634, 1648, 1649, 1652, 1655, 1658, 1660, 1663, 1664, 1670, 1672, 1678, 1679, 1684, 1685, 1693, 1694, 1702, 1705, 1715]
private def trialIndexPart480 : List ℕ := [1723, 1727, 1729, 1730, 1732, 1733, 1744, 1748, 1754, 1757, 1762, 1763, 1765, 1768, 1769, 1772, 1777, 1778, 1784, 1789, 1790, 1795, 1802, 1805, 1807, 1810, 1814, 1817, 1820, 1828, 1834, 1835, 1837, 1844, 1847, 1849, 1853, 1858, 1862, 1865, 1868, 1879, 1882, 1883, 1888, 1895, 1897, 1900, 1909, 1910, 1915, 1922, 1924, 1925, 1930, 1937, 1939, 1943, 1952, 1954, 1957, 1958, 1960, 1963, 1964, 1970, 1972, 1982, 1993, 1999, 2000, 2002, 2005, 2008, 2009, 2012, 2023, 2024, 2027, 2035, 2038, 2044, 2045, 2048, 2054, 2062, 2063, 2065, 2068, 2075, 2077, 2078, 2087, 2099, 2104, 2107, 2108, 2113, 2114, 2119, 2120, 2125, 2128, 2129, 2134, 2135, 2140, 2143, 2147, 2162, 2167, 2168, 2173, 2177, 2180, 2185, 2194, 2197, 2203, 2209]
private def trialIndexPart600 : List ℕ := [2210, 2219, 2222, 2224, 2227, 2230, 2239, 2240, 2245, 2252, 2255, 2257, 2258, 2260, 2272, 2273, 2279, 2282, 2290, 2294, 2297, 2300, 2309, 2317, 2318, 2320, 2323, 2324, 2327, 2330, 2335, 2338, 2344, 2350, 2359, 2360, 2363, 2365, 2374, 2378, 2390, 2392, 2393, 2395, 2398, 2399, 2405, 2407, 2414, 2429, 2434, 2437, 2443, 2450, 2453, 2458, 2464, 2465, 2467, 2470, 2474, 2477, 2482, 2483, 2485, 2492, 2495, 2498, 2500, 2503, 2504, 2509, 2510, 2518, 2524, 2528, 2537, 2539, 2542, 2548, 2549, 2552, 2555, 2558, 2572, 2575, 2582, 2584, 2588, 2593, 2597, 2603, 2612, 2614, 2615, 2617, 2629, 2635, 2638, 2639, 2647, 2650, 2653, 2660, 2665, 2672, 2674, 2689, 2692, 2695, 2698, 2702, 2705, 2707, 2708, 2714, 2717, 2719, 2720, 2723]
private def trialIndexPart720 : List ℕ := [2734, 2737, 2738, 2740, 2749, 2750, 2752, 2758, 2759, 2762, 2764, 2777, 2780, 2783, 2785, 2789, 2794, 2810, 2818, 2819, 2822, 2824, 2825, 2827, 2828, 2833, 2840, 2843, 2845, 2849, 2854, 2857, 2867, 2869, 2870, 2873, 2888, 2890, 2894, 2899, 2902, 2905, 2909, 2912, 2918, 2920, 2923, 2924, 2927, 2929, 2932, 2933, 2938, 2939, 2947, 2950, 2960, 2962, 2968, 2975, 2989, 2992, 3002, 3004, 3013, 3017, 3020, 3022, 3025, 3032, 3035, 3038, 3043, 3044, 3049, 3055, 3059, 3064, 3065, 3070, 3074, 3080, 3085, 3097, 3098, 3100, 3104, 3107, 3109, 3113, 3122, 3127, 3130, 3133, 3134, 3137, 3142, 3148, 3149, 3154, 3157, 3160, 3163, 3167, 3170, 3175, 3178, 3179, 3182, 3185, 3188, 3193, 3197, 3209, 3212, 3223, 3224, 3233, 3235, 3239]
private def trialIndexPart840 : List ℕ := [3244, 3259, 3263, 3272, 3274, 3275, 3280, 3283, 3284, 3287, 3289, 3298, 3302, 3308, 3317, 3325, 3328, 3329, 3335, 3338, 3343, 3344, 3349, 3350, 3353, 3358, 3365, 3367, 3379, 3380, 3388, 3389, 3394, 3395, 3400, 3410, 3412, 3413, 3415, 3419, 3427, 3430, 3433, 3434, 3440, 3448, 3452, 3454, 3457, 3472, 3473, 3478, 3479, 3482, 3484, 3487, 3490, 3494, 3497, 3499, 3505, 3508, 3512, 3518, 3520, 3527, 3533, 3538, 3550, 3553, 3559, 3562, 3563, 3574, 3578, 3587, 3592, 3595, 3602, 3604, 3605, 3608, 3613, 3617, 3620, 3622, 3625, 3640, 3647, 3652, 3653, 3659, 3664, 3665, 3673, 3674, 3683, 3695, 3704, 3707, 3715, 3724, 3727, 3728, 3737, 3739, 3742, 3743, 3748, 3752, 3757, 3760, 3763, 3767, 3769, 3772, 3773, 3778, 3779, 3785]
private def trialIndexPart960 : List ℕ := [3787, 3790, 3793, 3794, 3800, 3802, 3809, 3818, 3820, 3823, 3833, 3835, 3839, 3842, 3844, 3848, 3850, 3857, 3860, 3862, 3869, 3875, 3877, 3878, 3893, 3895, 3907, 3910, 3913, 3919, 3925, 3932, 3935, 3937, 3938, 3940, 3949, 3952, 3958, 3962, 3965, 3967, 3973, 3974, 3980, 3995, 4003, 4004, 4007, 4018, 4025, 4028, 4033, 4039, 4042, 4043, 4045, 4049, 4054, 4057, 4060, 4072, 4079, 4082, 4084, 4088, 4094, 4103, 4108, 4109, 4114, 4115, 4117, 4120, 4130, 4133, 4135, 4142, 4144, 4145, 4147, 4154, 4157, 4163, 4175, 4180, 4183, 4187, 4192, 4193, 4208, 4210, 4213, 4214, 4220, 4222, 4229, 4232, 4249, 4255, 4259, 4262, 4267, 4268, 4270, 4280, 4285, 4289, 4297, 4298, 4303, 4310, 4312, 4313, 4319, 4322, 4330, 4333, 4337, 4339]
private def trialIndexPart1080 : List ℕ := [4343, 4345, 4348, 4352, 4355, 4358, 4364, 4367, 4369, 4372, 4375, 4379, 4388, 4390, 4400, 4402, 4408, 4409, 4414, 4417, 4418, 4423, 4429, 4430, 4432, 4442, 4445, 4460, 4463, 4465, 4469, 4474, 4480, 4483, 4484, 4498, 4499, 4502, 4504, 4505, 4513, 4519, 4520, 4523, 4528, 4532, 4544, 4550, 4553, 4562, 4565, 4567, 4574, 4577, 4579, 4585, 4589, 4592, 4598, 4600, 4603, 4609, 4612, 4618, 4619, 4627, 4637, 4639, 4640, 4645, 4654, 4658, 4660, 4667, 4669, 4670, 4673, 4684, 4687, 4694, 4697, 4700, 4705, 4708, 4709, 4714, 4715, 4717, 4718, 4729, 4730, 4732, 4735, 4738, 4744, 4747, 4754, 4759, 4765, 4768, 4772, 4774, 4792, 4799, 4805, 4808, 4810, 4813, 4814, 4820, 4823, 4829, 4837, 4838, 4843, 4847, 4858, 4859, 4865, 4868]
private def trialIndexPart1200 : List ℕ := [4870, 4873, 4882, 4883, 4889, 4892, 4894, 4900, 4904, 4907, 4913, 4915, 4918, 4924, 4927, 4928, 4934, 4940, 4942, 4949, 4952, 4960, 4963, 4964, 4969, 4973, 4982, 4985, 5002, 5003, 5017, 5018, 5029, 5032, 5033, 5038, 5044, 5045, 5048, 5050, 5054, 5065, 5068, 5069, 5074, 5078, 5080, 5083, 5087, 5089, 5095]
private def trialIndices : List ℕ := trialIndexPart0 ++ trialIndexPart120 ++ trialIndexPart240 ++ trialIndexPart360 ++ trialIndexPart480 ++ trialIndexPart600 ++ trialIndexPart720 ++ trialIndexPart840 ++ trialIndexPart960 ++ trialIndexPart1080 ++ trialIndexPart1200

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem trialIndices_verified :
    indexBits trialIndices = sieveKernel 0 5100 trialSmall := by decide +kernel

private def trialLarge : List ℕ := trialIndices.map (fun i => 2 * (i + 1) + 1)

private lemma trialLarge_sound (d : ℕ) (hd : d ∈ trialLarge) : 3 ≤ d ∧ d % 2 = 1 := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
  omega

private lemma trialLarge_cover (d : ℕ) (hp : d.Prime) (hn : d ≠ 2) (h : d ≤ 10199) : d ∈ trialLarge := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hn)
  let i := d / 2
  have hi : i < 5100 := by dsimp [i]; omega
  have he : 2 * (0 + i) + 1 = d := by dsimp [i]; omega
  have hp' := (sieveKernel_spec 0 5100 trialSmall i trialSmall_sound
    (fun p hp hn hs => trialSmall_cover i p hi hp hn (by simpa using hs)) hi (by decide)).2 (he ▸ hp)
  rw [← trialIndices_verified, indexBits_get] at hp'
  obtain ⟨j, hj, he'⟩ := hp'
  exact List.mem_map.mpr ⟨j, hj, by rw [← he']; simpa using he⟩

private def primesWithin (a b : ℕ) : Finset ℕ := b.primesLE \ a.primesLE

private lemma mem_primesWithin {a b p : ℕ} : p ∈ primesWithin a b ↔ a < p ∧ p ≤ b ∧ p.Prime := by
  simp only [primesWithin, Finset.mem_sdiff, Nat.mem_primesLE]
  by_cases hp : p.Prime <;> simp [hp, Nat.not_le, and_comm]

private structure PrimeBin where
  lo : ℕ
  hi : ℕ
  count : ℕ

private def PrimeBin.Valid (bin : PrimeBin) : Prop :=
  bin.lo ≤ bin.hi ∧ bin.count = (primesWithin bin.lo bin.hi).card

private def countPrimeBin (base bits : ℕ) (bin : PrimeBin) : ℕ :=
  let start := (bin.lo + 1) / 2
  let stop := (bin.hi + 1) / 2
  bitCount (bits >>> (start - base)) (stop - start) 20 27 +
    if bin.lo < 2 ∧ 2 ≤ bin.hi then 1 else 0

private lemma countPrimeBin_spec (base len : ℕ) (bin : PrimeBin) (hab : bin.lo ≤ bin.hi)
    (hbase : base ≤ (bin.lo + 1) / 2) (hstop : (bin.hi + 1) / 2 ≤ base + len)
    (hcap : base + len ≤ 52000000) (hlen : len ≤ 4000000) :
    countPrimeBin base (sieveKernel base len trialLarge) bin = (primesWithin bin.lo bin.hi).card := by
  let start := (bin.lo + 1) / 2
  let stop := (bin.hi + 1) / 2
  have hab' : start ≤ stop := by dsimp [start, stop]; omega
  have hn : stop - start ≤ len := by omega
  unfold countPrimeBin
  change bitCount (sieveKernel base len trialLarge >>> (start - base)) (stop - start) 20 27 +
    (if bin.lo < 2 ∧ 2 ≤ bin.hi then 1 else 0) = _
  rw [bitCount_spec _ _ _ _ (by decide) (by omega) (by omega)]
  let f (i : ℕ) := 2 * (start + i) + 1
  have hf : Function.Injective f := by intro i j h; dsimp [f] at h; omega
  have hprime (i : ℕ) (hi : i < stop - start) :
      (sieveKernel base len trialLarge >>> (start - base)).testBit i = true ↔ (f i).Prime := by
    rw [Nat.testBit_shiftRight,
      sieveKernel_spec base len trialLarge (start - base + i) trialLarge_sound ?_ (by omega) (by omega)]
    · suffices base + (start - base + i) = start + i by simpa [f, this]
      omega
    · intro d hp htwo hsq
      apply trialLarge_cover d hp htwo
      by_contra! hh
      have hm := Nat.mul_le_mul hh hh
      omega
  have hsum (i : ℕ) (hi : i ∈ Finset.range (stop - start)) :
      (if (sieveKernel base len trialLarge >>> (start - base)).testBit i then 1 else 0) =
        if (f i).Prime then 1 else 0 := by
    exact if_congr (hprime i (Finset.mem_range.mp hi)) rfl rfl
  rw [Finset.sum_congr rfl hsum, Finset.sum_boole]
  let iset := (Finset.range (stop - start)).filter (fun i => (f i).Prime)
  have hset : iset.image f = (primesWithin bin.lo bin.hi).erase 2 := by
    ext p
    simp only [iset, Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_erase, mem_primesWithin]
    constructor
    · rintro ⟨i, ⟨hi, hp⟩, rfl⟩
      dsimp [f, start, stop] at *
      exact ⟨by omega, by omega, by omega, hp⟩
    · rintro ⟨h2, ha, hb, hp⟩
      have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
      let i := p / 2 - start
      have he : f i = p := by dsimp [i, f, start]; omega
      exact ⟨i, ⟨by dsimp [i, start, stop]; omega, he ▸ hp⟩, he⟩
  change iset.card + _ = _
  rw [← Finset.card_image_of_injective iset hf, hset]
  by_cases h : bin.lo < 2 ∧ 2 ≤ bin.hi
  · have hm : 2 ∈ primesWithin bin.lo bin.hi := mem_primesWithin.mpr ⟨h.1, h.2, Nat.prime_two⟩
    rw [if_pos h, Finset.card_erase_of_mem hm, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨2, hm⟩)]
  · have hm : 2 ∉ primesWithin bin.lo bin.hi := fun hm => h ⟨(mem_primesWithin.mp hm).1, (mem_primesWithin.mp hm).2.1⟩
    rw [if_neg h, Finset.erase_eq_of_notMem hm, Nat.add_zero]

private def checkPrimeBins (base len : ℕ) (bins : List PrimeBin) : Bool :=
  let bits := sieveKernel base len trialLarge
  decide (base + len ≤ 52000000 ∧ len ≤ 4000000) &&
  bins.all (fun bin => decide (bin.lo ≤ bin.hi ∧ base ≤ (bin.lo + 1) / 2 ∧
    (bin.hi + 1) / 2 ≤ base + len) && (countPrimeBin base bits bin == bin.count))

private lemma checkPrimeBins_sound {base len : ℕ} {bins : List PrimeBin}
    (h : checkPrimeBins base len bins = true) (bin : PrimeBin) (hm : bin ∈ bins) : bin.Valid := by
  simp only [checkPrimeBins, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hlo, hbase, hstop⟩, hcount⟩ := h.2 bin hm
  exact ⟨hlo, hcount.symm.trans (countPrimeBin_spec base len bin hlo hbase hstop h.1.1 h.1.2)⟩


private def countBins37 : List PrimeBin := [
  ⟨56527195, 56775104, 14024⟩,
  ⟨56775104, 56817957, 2427⟩,
  ⟨56817957, 56817958, 0⟩,
  ⟨56817958, 57218659, 22370⟩,
  ⟨57218659, 57657739, 24620⟩,
  ⟨57657739, 57665679, 451⟩,
  ⟨57665679, 57954317, 16074⟩,
  ⟨57954317, 57954318, 0⟩,
  ⟨57954318, 58116192, 9050⟩,
  ⟨58116192, 58570224, 25425⟩,
  ⟨58570224, 58810894, 13500⟩,
  ⟨58810894, 59027803, 12085⟩,
  ⟨59027803, 59113404, 4774⟩,
  ⟨59113404, 59113405, 0⟩,
  ⟨59113405, 59488957, 20896⟩,
  ⟨59488957, 59953714, 25978⟩,
  ⟨59953714, 59987113, 1847⟩,
  ⟨59987113, 60295673, 17217⟩,
  ⟨60295673, 60295674, 0⟩,
  ⟨60295674, 60422102, 7122⟩,
  ⟨60422102, 60894149, 26397⟩,
  ⟨60894149, 61186856, 16264⟩,
  ⟨61186856, 61369884, 10135⟩,
  ⟨61369884, 61501587, 7382⟩,
  ⟨61501587, 61501588, 0⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins37_verified : checkPrimeBins 28263598 2487196 countBins37 = true := by
  decide +kernel

private def countBins38 : List PrimeBin := [
  ⟨61501588, 61849336, 19313⟩,
  ⟨61849336, 62332533, 26982⟩,
  ⟨62332533, 62410593, 4343⟩,
  ⟨62410593, 62731619, 17833⟩,
  ⟨62731619, 62731620, 0⟩,
  ⟨62731620, 62819505, 4934⟩,
  ⟨62819505, 63310282, 27311⟩,
  ⟨63310282, 63658805, 19410⟩,
  ⟨63658805, 63804893, 8192⟩,
  ⟨63804893, 63986252, 10111⟩,
  ⟨63986252, 63986253, 0⟩,
  ⟨63986253, 64303368, 17691⟩,
  ⟨64303368, 64805738, 27742⟩,
  ⟨64805738, 64931982, 7014⟩,
  ⟨64931982, 65265978, 18507⟩,
  ⟨65265978, 65265979, 0⟩,
  ⟨65265979, 65312032, 2606⟩,
  ⟨65312032, 65822282, 28330⟩,
  ⟨65822282, 66230622, 22793⟩,
  ⟨66230622, 66336518, 5943⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins38_verified : checkPrimeBins 30750794 2417465 countBins38 = true := by
  decide +kernel

private def countBins39 : List PrimeBin := [
  ⟨66336518, 66571298, 13034⟩,
  ⟨66571298, 66571299, 0⟩,
  ⟨66571299, 66854772, 15745⟩,
  ⟨66854772, 67108863, 14092⟩,
  ⟨67108863, 67108864, 0⟩,
  ⟨67108864, 67377074, 14897⟩,
  ⟨67377074, 67555234, 9940⟩,
  ⟨67555234, 67902724, 19274⟩,
  ⟨67902724, 67902725, 0⟩,
  ⟨67902725, 67903457, 44⟩,
  ⟨67903457, 68433952, 29372⟩,
  ⟨68433952, 68906340, 26147⟩,
  ⟨68906340, 68968592, 3409⟩,
  ⟨68968592, 69260779, 16135⟩,
  ⟨69260779, 69260780, 0⟩,
  ⟨69260780, 69507409, 13773⟩,
  ⟨69507409, 70050435, 30055⟩,
  ⟨70050435, 70284466, 12946⟩,
  ⟨70284466, 70597704, 17424⟩,
  ⟨70597704, 70645995, 2607⟩,
  ⟨70645995, 70645996, 0⟩,
  ⟨70645996, 71149248, 27838⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins39_verified : checkPrimeBins 33168259 2406365 countBins39 = true := by
  decide +kernel

private def countBins40 : List PrimeBin := [
  ⟨71149248, 71690156, 29970⟩,
  ⟨71690156, 71705101, 803⟩,
  ⟨71705101, 72058915, 19502⟩,
  ⟨72058915, 72058916, 0⟩,
  ⟨72058916, 72265297, 11527⟩,
  ⟨72265297, 72829869, 31159⟩,
  ⟨72829869, 73123959, 16267⟩,
  ⟨73123959, 73398852, 15151⟩,
  ⟨73398852, 73500094, 5537⟩,
  ⟨73500094, 73500095, 0⟩,
  ⟨73500095, 73972280, 26156⟩,
  ⟨73972280, 74550188, 31752⟩,
  ⟨74550188, 74586438, 1982⟩,
  ⟨74586438, 74970096, 21188⟩,
  ⟨74970096, 74970097, 1⟩,
  ⟨74970097, 75132611, 8930⟩,
  ⟨75132611, 75719584, 32464⟩,
  ⟨75719584, 76078168, 19847⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins40_verified : checkPrimeBins 35574624 2464460 countBins40 = true := by
  decide +kernel

private def countBins41 : List PrimeBin := [
  ⟨76078168, 76311143, 12774⟩,
  ⟨76311143, 76469498, 8704⟩,
  ⟨76469498, 76469499, 0⟩,
  ⟨76469499, 76907323, 24022⟩,
  ⟨76907323, 77508161, 33091⟩,
  ⟨77508161, 77599731, 5044⟩,
  ⟨77599731, 77998888, 21951⟩,
  ⟨77998888, 77998889, 1⟩,
  ⟨77998889, 78113693, 6328⟩,
  ⟨78113693, 78723956, 33465⟩,
  ⟨78723956, 79151726, 23554⟩,
  ⟨79151726, 79338986, 10222⟩,
  ⟨79338986, 79558866, 12113⟩,
  ⟨79558866, 79558867, 1⟩,
  ⟨79558867, 79958821, 21999⟩,
  ⟨79958821, 80583499, 34294⟩,
  ⟨80583499, 80734761, 8276⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins41_verified : checkPrimeBins 38039084 2328297 countBins41 = true := by
  decide +kernel

private def countBins42 : List PrimeBin := [
  ⟨80734761, 81150044, 23039⟩,
  ⟨81150044, 81150045, 0⟩,
  ⟨81150045, 81213057, 3453⟩,
  ⟨81213057, 81847534, 34804⟩,
  ⟨81847534, 82349457, 27507⟩,
  ⟨82349457, 82486967, 7537⟩,
  ⟨82486967, 82773045, 15674⟩,
  ⟨82773045, 82773046, 0⟩,
  ⟨82773046, 83131396, 19709⟩,
  ⟨83131396, 83780860, 35530⟩,
  ⟨83780860, 83996446, 11950⟩,
  ⟨83996446, 84428506, 23515⟩,
  ⟨84428506, 84428507, 1⟩,
  ⟨84428507, 84435397, 369⟩,
  ⟨84435397, 85095048, 36084⟩,
  ⟨85095048, 85676376, 31856⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins42_verified : checkPrimeBins 40367381 2470807 countBins42 = true := by
  decide +kernel

private def countBins43 : List PrimeBin := [
  ⟨85676376, 85759853, 4554⟩,
  ⟨85759853, 86117077, 19597⟩,
  ⟨86117077, 86117078, 0⟩,
  ⟨86117078, 86429851, 17063⟩,
  ⟨86429851, 87105084, 36973⟩,
  ⟨87105084, 87389904, 15550⟩,
  ⟨87389904, 87785592, 21542⟩,
  ⟨87785592, 87839419, 2958⟩,
  ⟨87839419, 87839420, 0⟩,
  ⟨87839420, 88471416, 34680⟩,
  ⟨88471416, 89137702, 36354⟩,
  ⟨89137702, 89162598, 1394⟩,
  ⟨89162598, 89596208, 23606⟩,
  ⟨89596208, 89596209, 0⟩,
  ⟨89596209, 89859180, 14259⟩,
  ⟨89859180, 90561204, 38429⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins43_verified : checkPrimeBins 42838188 2442414 countBins43 = true := by
  decide +kernel

private def countBins44 : List PrimeBin := [
  ⟨90561204, 90920457, 19591⟩,
  ⟨90920457, 91268713, 19043⟩,
  ⟨91268713, 91388133, 6533⟩,
  ⟨91388133, 91388134, 0⟩,
  ⟨91388134, 91981749, 32364⟩,
  ⟨91981749, 92700356, 39136⟩,
  ⟨92700356, 92738866, 2102⟩,
  ⟨92738866, 93215896, 25932⟩,
  ⟨93215896, 93215897, 1⟩,
  ⟨93215897, 93424577, 11387⟩,
  ⟨93424577, 94154456, 39763⟩,
  ⟨94154456, 94593645, 23871⟩,
  ⟨94593645, 94890037, 16244⟩,
  ⟨94890037, 95080214, 10387⟩,
  ⟨95080214, 95080215, 0⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins44_verified : checkPrimeBins 45280602 2259506 countBins44 = true := by
  decide +kernel

private def countBins45 : List PrimeBin := [
  ⟨95080215, 95631365, 30012⟩,
  ⟨95631365, 96378485, 40590⟩,
  ⟨96378485, 96485518, 5813⟩,
  ⟨96485518, 96981819, 27061⟩,
  ⟨96981819, 96981820, 0⟩,
  ⟨96981820, 97131441, 8139⟩,
  ⟨97131441, 97890280, 41301⟩,
  ⟨97890280, 98655047, 41601⟩,
  ⟨98655047, 98921456, 14302⟩,
  ⟨98921456, 98921457, 0⟩,
  ⟨98921457, 99425789, 27300⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins45_verified : checkPrimeBins 47540108 2172787 countBins45 = true := by
  decide +kernel

private def countBins46 : List PrimeBin := [
  ⟨99425789, 100202552, 42293⟩,
  ⟨100202552, 100899886, 37683⟩,
  ⟨100899886, 100899887, 0⟩,
  ⟨100899887, 100985384, 4693⟩,
  ⟨100985384, 101774332, 42813⟩,
  ⟨101774332, 102569443, 43295⟩,
  ⟨102569443, 102917884, 18886⟩,
  ⟨102917884, 102917885, 0⟩,
  ⟨102917885, 103370766, 24511⟩,
  ⟨103370766, 103999999, 34110⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins46_verified : checkPrimeBins 49712895 2287105 countBins46 = true := by
  decide +kernel

private abbrev CertifiedPrimeBins := { bins : List PrimeBin // ∀ bin ∈ bins, bin.Valid }

private def certifiedPrimeBatches : List CertifiedPrimeBins := [
  ⟨countBins37, checkPrimeBins_sound countBins37_verified⟩,
  ⟨countBins38, checkPrimeBins_sound countBins38_verified⟩,
  ⟨countBins39, checkPrimeBins_sound countBins39_verified⟩,
  ⟨countBins40, checkPrimeBins_sound countBins40_verified⟩,
  ⟨countBins41, checkPrimeBins_sound countBins41_verified⟩,
  ⟨countBins42, checkPrimeBins_sound countBins42_verified⟩,
  ⟨countBins43, checkPrimeBins_sound countBins43_verified⟩,
  ⟨countBins44, checkPrimeBins_sound countBins44_verified⟩,
  ⟨countBins45, checkPrimeBins_sound countBins45_verified⟩,
  ⟨countBins46, checkPrimeBins_sound countBins46_verified⟩]

private def allPrimeBins : List PrimeBin := certifiedPrimeBatches.flatMap Subtype.val

private lemma allPrimeBins_sound (bin : PrimeBin) (h : bin ∈ allPrimeBins) : bin.Valid := by
  change bin ∈ certifiedPrimeBatches.flatMap Subtype.val at h
  obtain ⟨batch, _, hbin⟩ := List.mem_flatMap.mp h
  exact batch.property bin hbin

private def asTriple (bin : PrimeBin) : ℕ × ℕ × ℕ := (bin.lo, bin.hi, bin.count)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem triples_eq : allPrimeBins.map asTriple =
  [
    (56527195, 56775104, 14024),
    (56775104, 56817957, 2427),
    (56817957, 56817958, 0),
    (56817958, 57218659, 22370),
    (57218659, 57657739, 24620),
    (57657739, 57665679, 451),
    (57665679, 57954317, 16074),
    (57954317, 57954318, 0),
    (57954318, 58116192, 9050),
    (58116192, 58570224, 25425),
    (58570224, 58810894, 13500),
    (58810894, 59027803, 12085),
    (59027803, 59113404, 4774),
    (59113404, 59113405, 0),
    (59113405, 59488957, 20896),
    (59488957, 59953714, 25978),
    (59953714, 59987113, 1847),
    (59987113, 60295673, 17217),
    (60295673, 60295674, 0),
    (60295674, 60422102, 7122),
    (60422102, 60894149, 26397),
    (60894149, 61186856, 16264),
    (61186856, 61369884, 10135),
    (61369884, 61501587, 7382),
    (61501587, 61501588, 0),
    (61501588, 61849336, 19313),
    (61849336, 62332533, 26982),
    (62332533, 62410593, 4343),
    (62410593, 62731619, 17833),
    (62731619, 62731620, 0),
    (62731620, 62819505, 4934),
    (62819505, 63310282, 27311),
    (63310282, 63658805, 19410),
    (63658805, 63804893, 8192),
    (63804893, 63986252, 10111),
    (63986252, 63986253, 0),
    (63986253, 64303368, 17691),
    (64303368, 64805738, 27742),
    (64805738, 64931982, 7014),
    (64931982, 65265978, 18507),
    (65265978, 65265979, 0),
    (65265979, 65312032, 2606),
    (65312032, 65822282, 28330),
    (65822282, 66230622, 22793),
    (66230622, 66336518, 5943),
    (66336518, 66571298, 13034),
    (66571298, 66571299, 0),
    (66571299, 66854772, 15745),
    (66854772, 67108863, 14092),
    (67108863, 67108864, 0),
    (67108864, 67377074, 14897),
    (67377074, 67555234, 9940),
    (67555234, 67902724, 19274),
    (67902724, 67902725, 0),
    (67902725, 67903457, 44),
    (67903457, 68433952, 29372),
    (68433952, 68906340, 26147),
    (68906340, 68968592, 3409),
    (68968592, 69260779, 16135),
    (69260779, 69260780, 0),
    (69260780, 69507409, 13773),
    (69507409, 70050435, 30055),
    (70050435, 70284466, 12946),
    (70284466, 70597704, 17424),
    (70597704, 70645995, 2607),
    (70645995, 70645996, 0),
    (70645996, 71149248, 27838),
    (71149248, 71690156, 29970),
    (71690156, 71705101, 803),
    (71705101, 72058915, 19502),
    (72058915, 72058916, 0),
    (72058916, 72265297, 11527),
    (72265297, 72829869, 31159),
    (72829869, 73123959, 16267),
    (73123959, 73398852, 15151),
    (73398852, 73500094, 5537),
    (73500094, 73500095, 0),
    (73500095, 73972280, 26156),
    (73972280, 74550188, 31752),
    (74550188, 74586438, 1982),
    (74586438, 74970096, 21188),
    (74970096, 74970097, 1),
    (74970097, 75132611, 8930),
    (75132611, 75719584, 32464),
    (75719584, 76078168, 19847),
    (76078168, 76311143, 12774),
    (76311143, 76469498, 8704),
    (76469498, 76469499, 0),
    (76469499, 76907323, 24022),
    (76907323, 77508161, 33091),
    (77508161, 77599731, 5044),
    (77599731, 77998888, 21951),
    (77998888, 77998889, 1),
    (77998889, 78113693, 6328),
    (78113693, 78723956, 33465),
    (78723956, 79151726, 23554),
    (79151726, 79338986, 10222),
    (79338986, 79558866, 12113),
    (79558866, 79558867, 1),
    (79558867, 79958821, 21999),
    (79958821, 80583499, 34294),
    (80583499, 80734761, 8276),
    (80734761, 81150044, 23039),
    (81150044, 81150045, 0),
    (81150045, 81213057, 3453),
    (81213057, 81847534, 34804),
    (81847534, 82349457, 27507),
    (82349457, 82486967, 7537),
    (82486967, 82773045, 15674),
    (82773045, 82773046, 0),
    (82773046, 83131396, 19709),
    (83131396, 83780860, 35530),
    (83780860, 83996446, 11950),
    (83996446, 84428506, 23515),
    (84428506, 84428507, 1),
    (84428507, 84435397, 369),
    (84435397, 85095048, 36084),
    (85095048, 85676376, 31856),
    (85676376, 85759853, 4554),
    (85759853, 86117077, 19597),
    (86117077, 86117078, 0),
    (86117078, 86429851, 17063),
    (86429851, 87105084, 36973),
    (87105084, 87389904, 15550),
    (87389904, 87785592, 21542),
    (87785592, 87839419, 2958),
    (87839419, 87839420, 0),
    (87839420, 88471416, 34680),
    (88471416, 89137702, 36354),
    (89137702, 89162598, 1394),
    (89162598, 89596208, 23606),
    (89596208, 89596209, 0),
    (89596209, 89859180, 14259),
    (89859180, 90561204, 38429),
    (90561204, 90920457, 19591),
    (90920457, 91268713, 19043),
    (91268713, 91388133, 6533),
    (91388133, 91388134, 0),
    (91388134, 91981749, 32364),
    (91981749, 92700356, 39136),
    (92700356, 92738866, 2102),
    (92738866, 93215896, 25932),
    (93215896, 93215897, 1),
    (93215897, 93424577, 11387),
    (93424577, 94154456, 39763),
    (94154456, 94593645, 23871),
    (94593645, 94890037, 16244),
    (94890037, 95080214, 10387),
    (95080214, 95080215, 0),
    (95080215, 95631365, 30012),
    (95631365, 96378485, 40590),
    (96378485, 96485518, 5813),
    (96485518, 96981819, 27061),
    (96981819, 96981820, 0),
    (96981820, 97131441, 8139),
    (97131441, 97890280, 41301),
    (97890280, 98655047, 41601),
    (98655047, 98921456, 14302),
    (98921456, 98921457, 0),
    (98921457, 99425789, 27300),
    (99425789, 100202552, 42293),
    (100202552, 100899886, 37683),
    (100899886, 100899887, 0),
    (100899887, 100985384, 4693),
    (100985384, 101774332, 42813),
    (101774332, 102569443, 43295),
    (102569443, 102917884, 18886),
    (102917884, 102917885, 0),
    (102917885, 103370766, 24511),
    (103370766, 103999999, 34110)
  ] := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem solution (a b c : ℕ) (h : (a, b, c) ∈
  ([
    (56527195, 56775104, 14024),
    (56775104, 56817957, 2427),
    (56817957, 56817958, 0),
    (56817958, 57218659, 22370),
    (57218659, 57657739, 24620),
    (57657739, 57665679, 451),
    (57665679, 57954317, 16074),
    (57954317, 57954318, 0),
    (57954318, 58116192, 9050),
    (58116192, 58570224, 25425),
    (58570224, 58810894, 13500),
    (58810894, 59027803, 12085),
    (59027803, 59113404, 4774),
    (59113404, 59113405, 0),
    (59113405, 59488957, 20896),
    (59488957, 59953714, 25978),
    (59953714, 59987113, 1847),
    (59987113, 60295673, 17217),
    (60295673, 60295674, 0),
    (60295674, 60422102, 7122),
    (60422102, 60894149, 26397),
    (60894149, 61186856, 16264),
    (61186856, 61369884, 10135),
    (61369884, 61501587, 7382),
    (61501587, 61501588, 0),
    (61501588, 61849336, 19313),
    (61849336, 62332533, 26982),
    (62332533, 62410593, 4343),
    (62410593, 62731619, 17833),
    (62731619, 62731620, 0),
    (62731620, 62819505, 4934),
    (62819505, 63310282, 27311),
    (63310282, 63658805, 19410),
    (63658805, 63804893, 8192),
    (63804893, 63986252, 10111),
    (63986252, 63986253, 0),
    (63986253, 64303368, 17691),
    (64303368, 64805738, 27742),
    (64805738, 64931982, 7014),
    (64931982, 65265978, 18507),
    (65265978, 65265979, 0),
    (65265979, 65312032, 2606),
    (65312032, 65822282, 28330),
    (65822282, 66230622, 22793),
    (66230622, 66336518, 5943),
    (66336518, 66571298, 13034),
    (66571298, 66571299, 0),
    (66571299, 66854772, 15745),
    (66854772, 67108863, 14092),
    (67108863, 67108864, 0),
    (67108864, 67377074, 14897),
    (67377074, 67555234, 9940),
    (67555234, 67902724, 19274),
    (67902724, 67902725, 0),
    (67902725, 67903457, 44),
    (67903457, 68433952, 29372),
    (68433952, 68906340, 26147),
    (68906340, 68968592, 3409),
    (68968592, 69260779, 16135),
    (69260779, 69260780, 0),
    (69260780, 69507409, 13773),
    (69507409, 70050435, 30055),
    (70050435, 70284466, 12946),
    (70284466, 70597704, 17424),
    (70597704, 70645995, 2607),
    (70645995, 70645996, 0),
    (70645996, 71149248, 27838),
    (71149248, 71690156, 29970),
    (71690156, 71705101, 803),
    (71705101, 72058915, 19502),
    (72058915, 72058916, 0),
    (72058916, 72265297, 11527),
    (72265297, 72829869, 31159),
    (72829869, 73123959, 16267),
    (73123959, 73398852, 15151),
    (73398852, 73500094, 5537),
    (73500094, 73500095, 0),
    (73500095, 73972280, 26156),
    (73972280, 74550188, 31752),
    (74550188, 74586438, 1982),
    (74586438, 74970096, 21188),
    (74970096, 74970097, 1),
    (74970097, 75132611, 8930),
    (75132611, 75719584, 32464),
    (75719584, 76078168, 19847),
    (76078168, 76311143, 12774),
    (76311143, 76469498, 8704),
    (76469498, 76469499, 0),
    (76469499, 76907323, 24022),
    (76907323, 77508161, 33091),
    (77508161, 77599731, 5044),
    (77599731, 77998888, 21951),
    (77998888, 77998889, 1),
    (77998889, 78113693, 6328),
    (78113693, 78723956, 33465),
    (78723956, 79151726, 23554),
    (79151726, 79338986, 10222),
    (79338986, 79558866, 12113),
    (79558866, 79558867, 1),
    (79558867, 79958821, 21999),
    (79958821, 80583499, 34294),
    (80583499, 80734761, 8276),
    (80734761, 81150044, 23039),
    (81150044, 81150045, 0),
    (81150045, 81213057, 3453),
    (81213057, 81847534, 34804),
    (81847534, 82349457, 27507),
    (82349457, 82486967, 7537),
    (82486967, 82773045, 15674),
    (82773045, 82773046, 0),
    (82773046, 83131396, 19709),
    (83131396, 83780860, 35530),
    (83780860, 83996446, 11950),
    (83996446, 84428506, 23515),
    (84428506, 84428507, 1),
    (84428507, 84435397, 369),
    (84435397, 85095048, 36084),
    (85095048, 85676376, 31856),
    (85676376, 85759853, 4554),
    (85759853, 86117077, 19597),
    (86117077, 86117078, 0),
    (86117078, 86429851, 17063),
    (86429851, 87105084, 36973),
    (87105084, 87389904, 15550),
    (87389904, 87785592, 21542),
    (87785592, 87839419, 2958),
    (87839419, 87839420, 0),
    (87839420, 88471416, 34680),
    (88471416, 89137702, 36354),
    (89137702, 89162598, 1394),
    (89162598, 89596208, 23606),
    (89596208, 89596209, 0),
    (89596209, 89859180, 14259),
    (89859180, 90561204, 38429),
    (90561204, 90920457, 19591),
    (90920457, 91268713, 19043),
    (91268713, 91388133, 6533),
    (91388133, 91388134, 0),
    (91388134, 91981749, 32364),
    (91981749, 92700356, 39136),
    (92700356, 92738866, 2102),
    (92738866, 93215896, 25932),
    (93215896, 93215897, 1),
    (93215897, 93424577, 11387),
    (93424577, 94154456, 39763),
    (94154456, 94593645, 23871),
    (94593645, 94890037, 16244),
    (94890037, 95080214, 10387),
    (95080214, 95080215, 0),
    (95080215, 95631365, 30012),
    (95631365, 96378485, 40590),
    (96378485, 96485518, 5813),
    (96485518, 96981819, 27061),
    (96981819, 96981820, 0),
    (96981820, 97131441, 8139),
    (97131441, 97890280, 41301),
    (97890280, 98655047, 41601),
    (98655047, 98921456, 14302),
    (98921456, 98921457, 0),
    (98921457, 99425789, 27300),
    (99425789, 100202552, 42293),
    (100202552, 100899886, 37683),
    (100899886, 100899887, 0),
    (100899887, 100985384, 4693),
    (100985384, 101774332, 42813),
    (101774332, 102569443, 43295),
    (102569443, 102917884, 18886),
    (102917884, 102917885, 0),
    (102917885, 103370766, 24511),
    (103370766, 103999999, 34110)
  ] : List (ℕ × ℕ × ℕ))) :
    a ≤ b ∧ c = (b.primesLE \ a.primesLE).card := by
  rw [← triples_eq] at h
  obtain ⟨bin, hin, heq⟩ := List.mem_map.mp h
  have hvalid := allPrimeBins_sound bin hin
  obtain ⟨lo, hi, count⟩ := bin
  change (lo, hi, count) = (a, b, c) at heq
  injection heq with hlo htail
  injection htail with hhi hcount
  subst a
  subst b
  subst c
  exact hvalid

#print axioms solution
