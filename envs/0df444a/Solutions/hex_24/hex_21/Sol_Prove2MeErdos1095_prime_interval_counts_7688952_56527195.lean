-- Prove2me | solution 1 for Prove2MeErdos1095.prime_interval_counts_7688952_56527195
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T19:49:17.071419+00:00
-- url     : https://prove2.me/submissions/67374844-c85b-4fb8-bef3-7eeccea75908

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


private def countBins27 : List PrimeBin := [
  ⟨7688952, 7743678, 3435⟩,
  ⟨7743678, 7802598, 3687⟩,
  ⟨7802598, 7804175, 89⟩,
  ⟨7804175, 7842731, 2455⟩,
  ⟨7842731, 7842732, 0⟩,
  ⟨7842732, 7865145, 1432⟩,
  ⟨7865145, 7926591, 3863⟩,
  ⟨7926591, 7958651, 2011⟩,
  ⟨7958651, 7988517, 1906⟩,
  ⟨7988517, 7999586, 676⟩,
  ⟨7999586, 7999587, 0⟩,
  ⟨7999587, 8050927, 3196⟩,
  ⟨8050927, 8113824, 3935⟩,
  ⟨8113824, 8117824, 253⟩,
  ⟨8117824, 8159578, 2634⟩,
  ⟨8159578, 8159579, 0⟩,
  ⟨8159579, 8177213, 1094⟩,
  ⟨8177213, 8241097, 4054⟩,
  ⟨8241097, 8280181, 2435⟩,
  ⟨8280181, 8305480, 1596⟩,
  ⟨8305480, 8322770, 1089⟩,
  ⟨8322770, 8322771, 0⟩,
  ⟨8322771, 8370366, 2977⟩,
  ⟨8370366, 8388607, 1146⟩,
  ⟨8388607, 8388608, 0⟩,
  ⟨8388608, 8435759, 2939⟩,
  ⟨8435759, 8445785, 596⟩,
  ⟨8445785, 8489226, 2743⟩,
  ⟨8489226, 8489227, 1⟩,
  ⟨8489227, 8501663, 786⟩,
  ⟨8501663, 8568082, 4180⟩,
  ⟨8568082, 8614701, 2970⟩,
  ⟨8614701, 8635020, 1258⟩,
  ⟨8635020, 8659011, 1521⟩,
  ⟨8659011, 8659012, 0⟩,
  ⟨8659012, 8702481, 2716⟩,
  ⟨8702481, 8770469, 4293⟩,
  ⟨8770469, 8786996, 1041⟩,
  ⟨8786996, 8832192, 2803⟩,
  ⟨8832192, 8832193, 0⟩,
  ⟨8832193, 8838988, 407⟩,
  ⟨8838988, 8908042, 4287⟩,
  ⟨8908042, 8962736, 3427⟩,
  ⟨8962736, 8977636, 931⟩,
  ⟨8977636, 9008836, 1942⟩,
  ⟨9008836, 9008837, 1⟩,
  ⟨9008837, 9047773, 2422⟩,
  ⟨9047773, 9118458, 4379⟩,
  ⟨9118458, 9141991, 1486⟩,
  ⟨9141991, 9189013, 2927⟩,
  ⟨9189013, 9189014, 0⟩,
  ⟨9189014, 9189695, 52⟩,
  ⟨9189695, 9261489, 4508⟩,
  ⟨9261489, 9324832, 3935⟩,
  ⟨9324832, 9333844, 565⟩,
  ⟨9333844, 9372794, 2442⟩,
  ⟨9372794, 9372795, 0⟩,
  ⟨9372795, 9406764, 2102⟩,
  ⟨9406764, 9480254, 4534⟩,
  ⟨9480254, 9511329, 1950⟩,
  ⟨9511329, 9554318, 2660⟩,
  ⟨9554318, 9560250, 381⟩,
  ⟨9560250, 9560251, 0⟩,
  ⟨9560251, 9628961, 4293⟩,
  ⟨9628961, 9701556, 4500⟩,
  ⟨9701556, 9704187, 163⟩,
  ⟨9704187, 9751456, 2960⟩,
  ⟨9751456, 9751457, 1⟩,
  ⟨9751457, 9780000, 1740⟩,
  ⟨9780000, 9856406, 4738⟩,
  ⟨9856406, 9895588, 2433⟩,
  ⟨9895588, 9933409, 2321⟩,
  ⟨9933409, 9946486, 811⟩,
  ⟨9946486, 9946487, 1⟩,
  ⟨9946487, 10011013, 3950⟩,
  ⟨10011013, 10089224, 4891⟩,
  ⟨10089224, 10093500, 264⟩,
  ⟨10093500, 10145416, 3237⟩,
  ⟨10145416, 10145417, 0⟩,
  ⟨10145417, 10168046, 1382⟩,
  ⟨10168046, 10247483, 4881⟩,
  ⟨10247483, 10295370, 2982⟩,
  ⟨10295370, 10327541, 1985⟩,
  ⟨10327541, 10348325, 1268⟩,
  ⟨10348325, 10348326, 0⟩,
  ⟨10348326, 10408224, 3741⟩,
  ⟨10408224, 10489538, 5059⟩,
  ⟨10489538, 10501277, 731⟩,
  ⟨10501277, 10555292, 3348⟩,
  ⟨10555292, 10555293, 0⟩,
  ⟨10555293, 10571487, 1015⟩,
  ⟨10571487, 10654076, 5088⟩,
  ⟨10654076, 10711304, 3591⟩,
  ⟨10711304, 10737310, 1600⟩,
  ⟨10737310, 10766398, 1794⟩,
  ⟨10766398, 10766399, 0⟩,
  ⟨10766399, 10821195, 3342⟩,
  ⟨10821195, 10905735, 5251⟩,
  ⟨10905735, 10925530, 1207⟩,
  ⟨10925530, 10981726, 3482⟩,
  ⟨10981726, 10981727, 0⟩,
  ⟨10981727, 10990936, 552⟩,
  ⟨10990936, 11076802, 5314⟩,
  ⟨11076802, 11144040, 4122⟩,
  ⟨11144040, 11163339, 1214⟩,
  ⟨11163339, 11201361, 2365⟩,
  ⟨11201361, 11201362, 0⟩,
  ⟨11201362, 11250552, 3013⟩,
  ⟨11250552, 11338446, 5389⟩,
  ⟨11338446, 11366922, 1745⟩,
  ⟨11366922, 11425389, 3582⟩,
  ⟨11425389, 11425390, 0⟩,
  ⟨11425390, 11427027, 100⟩,
  ⟨11427027, 11516300, 5480⟩,
  ⟨11516300, 11594261, 4838⟩,
  ⟨11594261, 11606271, 742⟩,
  ⟨11606271, 11653897, 2955⟩,
  ⟨11653897, 11653898, 0⟩,
  ⟨11653898, 11696944, 2629⟩,
  ⟨11696944, 11788326, 5622⟩,
  ⟨11788326, 11826147, 2325⟩,
  ⟨11826147, 11880422, 3331⟩,
  ⟨11880422, 11886975, 389⟩,
  ⟨11886975, 11886976, 0⟩,
  ⟨11886976, 11973237, 5309⟩,
  ⟨11973237, 12062670, 5492⟩,
  ⟨12062670, 12066777, 254⟩,
  ⟨12066777, 12124715, 3523⟩,
  ⟨12124715, 12124716, 0⟩,
  ⟨12124716, 12161048, 2237⟩,
  ⟨12161048, 12256056, 5801⟩,
  ⟨12256056, 12303924, 2950⟩,
  ⟨12303924, 12351806, 2929⟩,
  ⟨12351806, 12367210, 993⟩,
  ⟨12367210, 12367211, 0⟩,
  ⟨12367211, 12448304, 4976⟩,
  ⟨12448304, 12545556, 5914⟩,
  ⟨12545556, 12550003, 268⟩,
  ⟨12550003, 12614555, 3949⟩,
  ⟨12614555, 12614556, 0⟩,
  ⟨12614556, 12643568, 1792⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins27_verified : checkPrimeBins 3844476 2477308 countBins27 = true := by
  decide +kernel

private def countBins28 : List PrimeBin := [
  ⟨12643568, 12742345, 6069⟩,
  ⟨12742345, 12801003, 3599⟩,
  ⟨12801003, 12841894, 2498⟩,
  ⟨12841894, 12866847, 1542⟩,
  ⟨12866847, 12866848, 0⟩,
  ⟨12866848, 12942221, 4533⟩,
  ⟨12942221, 13043332, 6150⟩,
  ⟨13043332, 13057024, 837⟩,
  ⟨13057024, 13124184, 4033⟩,
  ⟨13124184, 13124185, 0⟩,
  ⟨13124185, 13145233, 1304⟩,
  ⟨13145233, 13247930, 6267⟩,
  ⟨13247930, 13318165, 4288⟩,
  ⟨13318165, 13351429, 2008⟩,
  ⟨13351429, 13386668, 2154⟩,
  ⟨13386668, 13386669, 0⟩,
  ⟨13386669, 13455737, 4182⟩,
  ⟨13455737, 13560859, 6363⟩,
  ⟨13560859, 13584528, 1439⟩,
  ⟨13584528, 13654402, 4278⟩,
  ⟨13654402, 13654403, 0⟩,
  ⟨13654403, 13666803, 769⟩,
  ⟨13666803, 13773574, 6487⟩,
  ⟨13773574, 13856220, 5076⟩,
  ⟨13856220, 13881180, 1516⟩,
  ⟨13881180, 13927491, 2862⟩,
  ⟨13927491, 13927492, 0⟩,
  ⟨13927492, 13989626, 3704⟩,
  ⟨13989626, 14098919, 6635⟩,
  ⟨14098919, 14133345, 2105⟩,
  ⟨14133345, 14206041, 4366⟩,
  ⟨14206041, 14206042, 0⟩,
  ⟨14206042, 14209066, 187⟩,
  ⟨14209066, 14320074, 6776⟩,
  ⟨14320074, 14416012, 5878⟩,
  ⟨14416012, 14431949, 958⟩,
  ⟨14431949, 14490162, 3524⟩,
  ⟨14490162, 14490163, 1⟩,
  ⟨14490163, 14544698, 3287⟩,
  ⟨14544698, 14658328, 6851⟩,
  ⟨14658328, 14704333, 2802⟩,
  ⟨14704333, 14772846, 4181⟩,
  ⟨14772846, 14779966, 445⟩,
  ⟨14779966, 14779967, 0⟩,
  ⟨14779967, 14888258, 6536⟩,
  ⟨14888258, 14998420, 6631⟩,
  ⟨14998420, 15004572, 364⟩,
  ⟨15004572, 15075566, 4292⟩,
  ⟨15075566, 15075567, 0⟩,
  ⟨15075567, 15121795, 2797⟩,
  ⟨15121795, 15239934, 7123⟩,
  ⟨15239934, 15298389, 3565⟩,
  ⟨15298389, 15358995, 3673⟩,
  ⟨15358995, 15377078, 1063⟩,
  ⟨15377078, 15377079, 0⟩,
  ⟨15377079, 15478987, 6100⟩,
  ⟨15478987, 15599916, 7371⟩,
  ⟨15599916, 15604357, 272⟩,
  ⟨15604357, 15684620, 4841⟩,
  ⟨15684620, 15684621, 0⟩,
  ⟨15684621, 15721790, 2259⟩,
  ⟨15721790, 15844616, 7382⟩,
  ⟨15844616, 15916444, 4363⟩,
  ⟨15916444, 15968402, 3144⟩,
  ⟨15968402, 15998313, 1796⟩,
  ⟨15998313, 15998314, 0⟩,
  ⟨15998314, 16093155, 5688⟩,
  ⟨16093155, 16218882, 7582⟩,
  ⟨16218882, 16234773, 934⟩,
  ⟨16234773, 16318280, 5050⟩,
  ⟨16318280, 16318281, 0⟩,
  ⟨16318281, 16345592, 1596⟩,
  ⟨16345592, 16473291, 7688⟩,
  ⟨16473291, 16559469, 5155⟩,
  ⟨16559469, 16601988, 2588⟩,
  ⟨16601988, 16644646, 2585⟩,
  ⟨16644646, 16644647, 0⟩,
  ⟨16644647, 16731691, 5225⟩,
  ⟨16731691, 16777215, 2762⟩,
  ⟨16777215, 16777216, 0⟩,
  ⟨16777216, 16862407, 5132⟩,
  ⟨16862407, 16890659, 1680⟩,
  ⟨16890659, 16977539, 5286⟩,
  ⟨16977539, 16977540, 0⟩,
  ⟨16977540, 16994144, 997⟩,
  ⟨16994144, 17126910, 7987⟩,
  ⟨17126910, 17228473, 6002⟩,
  ⟨17228473, 17260713, 1954⟩,
  ⟨17260713, 17317090, 3414⟩,
  ⟨17317090, 17317091, 0⟩,
  ⟨17317091, 17395562, 4716⟩,
  ⟨17395562, 17531464, 8241⟩,
  ⟨17531464, 17573042, 2512⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins28_verified : checkPrimeBins 6321784 2464737 countBins28 = true := by
  decide +kernel

private def countBins29 : List PrimeBin := [
  ⟨17573042, 17663432, 5391⟩,
  ⟨17663432, 17663433, 0⟩,
  ⟨17663433, 17668428, 289⟩,
  ⟨17668428, 17806462, 8262⟩,
  ⟨17806462, 17924504, 7021⟩,
  ⟨17924504, 17945574, 1282⟩,
  ⟨17945574, 18016701, 4316⟩,
  ⟨18016701, 18016702, 0⟩,
  ⟨18016702, 18085773, 4059⟩,
  ⟨18085773, 18227068, 8412⟩,
  ⟨18227068, 18282994, 3429⟩,
  ⟨18282994, 18369466, 5151⟩,
  ⟨18369466, 18377036, 445⟩,
  ⟨18377036, 18377037, 0⟩,
  ⟨18377037, 18512977, 8065⟩,
  ⟨18512977, 18648655, 8168⟩,
  ⟨18648655, 18657609, 553⟩,
  ⟨18657609, 18744577, 5181⟩,
  ⟨18744577, 18744578, 0⟩,
  ⟨18744578, 18803371, 3489⟩,
  ⟨18803371, 18950272, 8790⟩,
  ⟨18950272, 19021628, 4220⟩,
  ⟨19021628, 19098321, 4565⟩,
  ⟨19098321, 19119469, 1251⟩,
  ⟨19119469, 19119470, 0⟩,
  ⟨19119470, 19247526, 7622⟩,
  ⟨19247526, 19397897, 9005⟩,
  ⟨19397897, 19402061, 234⟩,
  ⟨19402061, 19501859, 5961⟩,
  ⟨19501859, 19501860, 0⟩,
  ⟨19501860, 19549443, 2803⟩,
  ⟨19549443, 19702173, 9069⟩,
  ⟨19702173, 19790102, 5249⟩,
  ⟨19790102, 19856096, 3958⟩,
  ⟨19856096, 19891897, 2137⟩,
  ⟨19891897, 19891898, 0⟩,
  ⟨19891898, 20011221, 7101⟩,
  ⟨20011221, 20167558, 9306⟩,
  ⟨20167558, 20185905, 1131⟩,
  ⟨20185905, 20289735, 6107⟩,
  ⟨20289735, 20289736, 0⟩,
  ⟨20289736, 20325117, 2099⟩,
  ⟨20325117, 20483906, 9374⟩,
  ⟨20483906, 20589623, 6304⟩,
  ⟨20589623, 20643936, 3213⟩,
  ⟨20643936, 20695530, 3107⟩,
  ⟨20695530, 20695531, 0⟩,
  ⟨20695531, 20805216, 6510⟩,
  ⟨20805216, 20967756, 9608⟩,
  ⟨20967756, 21001416, 1999⟩,
  ⟨21001416, 21109441, 6424⟩,
  ⟨21109441, 21109442, 0⟩,
  ⟨21109442, 21131566, 1308⟩,
  ⟨21131566, 21296656, 9779⟩,
  ⟨21296656, 21421445, 7375⟩,
  ⟨21421445, 21463036, 2501⟩,
  ⟨21463036, 21531630, 4028⟩,
  ⟨21531630, 21531631, 0⟩,
  ⟨21531631, 21630715, 5896⟩,
  ⟨21630715, 21799704, 10030⟩,
  ⟨21799704, 21849874, 2967⟩,
  ⟨21849874, 21962263, 6714⟩,
  ⟨21962263, 21962264, 0⟩,
  ⟨21962264, 21970014, 441⟩,
  ⟨21970014, 22141654, 10101⟩,
  ⟨22141654, 22286872, 8500⟩,
  ⟨22286872, 22314635, 1653⟩,
  ⟨22314635, 22401509, 5110⟩,
  ⟨22401509, 22401510, 0⟩,
  ⟨22401510, 22488968, 5145⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins29_verified : checkPrimeBins 8786521 2457963 countBins29 = true := by
  decide +kernel

private def countBins30 : List PrimeBin := [
  ⟨22488968, 22664663, 10409⟩,
  ⟨22664663, 22732610, 4041⟩,
  ⟨22732610, 22841730, 6407⟩,
  ⟨22841730, 22849540, 485⟩,
  ⟨22849540, 22849541, 0⟩,
  ⟨22849541, 23020181, 10108⟩,
  ⟨23020181, 23187263, 9846⟩,
  ⟨23187263, 23200026, 723⟩,
  ⟨23200026, 23306531, 6310⟩,
  ⟨23306531, 23306532, 0⟩,
  ⟨23306532, 23381276, 4430⟩,
  ⟨23381276, 23563942, 10737⟩,
  ⟨23563942, 23651009, 5101⟩,
  ⟨23651009, 23748035, 5696⟩,
  ⟨23748035, 23772662, 1451⟩,
  ⟨23772662, 23772663, 0⟩,
  ⟨23772663, 23933566, 9478⟩,
  ⟨23933566, 24120546, 10982⟩,
  ⟨24120546, 24124029, 184⟩,
  ⟨24124029, 24248116, 7351⟩,
  ⟨24248116, 24248117, 0⟩,
  ⟨24248117, 24308987, 3633⟩,
  ⟨24308987, 24498900, 11130⟩,
  ⟨24498900, 24606510, 6324⟩,
  ⟨24606510, 24690297, 4981⟩,
  ⟨24690297, 24733079, 2531⟩,
  ⟨24733079, 24733080, 0⟩,
  ⟨24733080, 24883189, 8767⟩,
  ⟨24883189, 25077588, 11390⟩,
  ⟨25077588, 25098640, 1245⟩,
  ⟨25098640, 25227741, 7508⟩,
  ⟨25227741, 25227742, 0⟩,
  ⟨25227742, 25273506, 2662⟩,
  ⟨25273506, 25470955, 11582⟩,
  ⟨25470955, 25600613, 7597⟩,
  ⟨25600613, 25669946, 4030⟩,
  ⟨25669946, 25732296, 3662⟩,
  ⟨25732296, 25732297, 0⟩,
  ⟨25732297, 25870492, 8158⟩,
  ⟨25870492, 26072605, 11832⟩,
  ⟨26072605, 26112626, 2332⟩,
  ⟨26112626, 26246942, 7845⟩,
  ⟨26246942, 26246943, 0⟩,
  ⟨26246943, 26276297, 1705⟩,
  ⟨26276297, 26481580, 12042⟩,
  ⟨26481580, 26634879, 9020⟩,
  ⟨26634879, 26688467, 3156⟩,
  ⟨26688467, 26771881, 4821⟩,
  ⟨26771881, 26771882, 0⟩,
  ⟨26771882, 26896970, 7324⟩,
  ⟨26896970, 27107102, 12332⟩,
  ⟨27107102, 27167577, 3549⟩,
  ⟨27167577, 27307319, 8096⟩,
  ⟨27307319, 27307320, 0⟩,
  ⟨27307320, 27318876, 656⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins30_verified : checkPrimeBins 11244484 2414954 countBins30 = true := by
  decide +kernel

private def countBins31 : List PrimeBin := [
  ⟨27318876, 27532304, 12463⟩,
  ⟨27532304, 27710928, 10452⟩,
  ⟨27710928, 27747400, 2182⟩,
  ⟨27747400, 27853466, 6099⟩,
  ⟨27853466, 27853467, 0⟩,
  ⟨27853467, 27964176, 6504⟩,
  ⟨27964176, 28182646, 12723⟩,
  ⟨28182646, 28265147, 4828⟩,
  ⟨28265147, 28402822, 8031⟩,
  ⟨28402822, 28410536, 445⟩,
  ⟨28410536, 28410537, 0⟩,
  ⟨28410537, 28624719, 12504⟩,
  ⟨28624719, 28830450, 11936⟩,
  ⟨28830450, 28848349, 1020⟩,
  ⟨28848349, 28978747, 7592⟩,
  ⟨28978747, 28978748, 0⟩,
  ⟨28978748, 29073726, 5509⟩,
  ⟨29073726, 29300864, 13208⟩,
  ⟨29300864, 29407060, 6210⟩,
  ⟨29407060, 29529777, 7082⟩,
  ⟨29529777, 29558322, 1664⟩,
  ⟨29558322, 29558323, 0⟩,
  ⟨29558323, 29760478, 11766⟩,
  ⟨29760478, 29992981, 13581⟩,
  ⟨29992981, 29995201, 132⟩,
  ⟨29995201, 30149489, 9039⟩,
  ⟨30149489, 30149490, 0⟩,
  ⟨30149490, 30227301, 4519⟩,
  ⟨30227301, 30463451, 13667⟩,
  ⟨30463451, 30595106, 7687⟩,
  ⟨30595106, 30701446, 6225⟩,
  ⟨30701446, 30752479, 2941⟩,
  ⟨30752479, 30752480, 0⟩,
  ⟨30752480, 30941301, 10970⟩,
  ⟨30941301, 31183029, 13870⟩,
  ⟨31183029, 31207008, 1405⟩,
  ⟨31207008, 31367529, 9319⟩,
  ⟨31367529, 31367530, 0⟩,
  ⟨31367530, 31426646, 3420⟩,
  ⟨31426646, 31672166, 14168⟩,
  ⟨31672166, 31831149, 9200⟩,
  ⟨31831149, 31919604, 5142⟩,
  ⟨31919604, 31994880, 4366⟩,
  ⟨31994880, 31994881, 0⟩,
  ⟨31994881, 32168975, 10073⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins31_verified : checkPrimeBins 13659438 2425050 countBins31 = true := by
  decide +kernel

private def countBins32 : List PrimeBin := [
  ⟨32168975, 32420295, 14536⟩,
  ⟨32420295, 32467772, 2735⟩,
  ⟨32467772, 32634778, 9717⟩,
  ⟨32634778, 32634779, 0⟩,
  ⟨32634779, 32673578, 2219⟩,
  ⟨32673578, 32928840, 14718⟩,
  ⟨32928840, 33117128, 10878⟩,
  ⟨33117128, 33186096, 3997⟩,
  ⟨33186096, 33287474, 5877⟩,
  ⟨33287474, 33287475, 0⟩,
  ⟨33287475, 33445362, 9163⟩,
  ⟨33445362, 33554431, 6258⟩,
  ⟨33554431, 33554432, 0⟩,
  ⟨33554432, 33706653, 8774⟩,
  ⟨33706653, 33779471, 4239⟩,
  ⟨33779471, 33953224, 9987⟩,
  ⟨33953224, 33953225, 0⟩,
  ⟨33953225, 33969986, 953⟩,
  ⟨33969986, 34235376, 15172⟩,
  ⟨34235376, 34455060, 12587⟩,
  ⟨34455060, 34502839, 2766⟩,
  ⟨34502839, 34632289, 7467⟩,
  ⟨34632289, 34632290, 0⟩,
  ⟨34632290, 34772392, 7987⟩,
  ⟨34772392, 35044051, 15654⟩,
  ⟨35044051, 35144162, 5741⟩,
  ⟨35144162, 35317832, 10025⟩,
  ⟨35317832, 35324935, 409⟩,
  ⟨35324935, 35324936, 0⟩,
  ⟨35324936, 35593752, 15466⟩,
  ⟨35593752, 35847046, 14581⟩,
  ⟨35847046, 35871828, 1408⟩,
  ⟨35871828, 36031434, 9201⟩,
  ⟨36031434, 36031435, 0⟩,
  ⟨36031435, 36152076, 6919⟩,
  ⟨36152076, 36434514, 16215⟩,
  ⟨36434514, 36563987, 7446⟩,
  ⟨36563987, 36719158, 8862⟩,
  ⟨36719158, 36752063, 1876⟩,
  ⟨36752063, 36752064, 0⟩,
  ⟨36752064, 37006026, 14563⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins32_verified : checkPrimeBins 16084488 2418525 countBins32 = true := by
  decide +kernel

private def countBins33 : List PrimeBin := [
  ⟨37006026, 37295135, 16602⟩,
  ⟨37295135, 37295267, 7⟩,
  ⟨37295267, 37487105, 11012⟩,
  ⟨37487105, 37487106, 0⟩,
  ⟨37487106, 37586503, 5697⟩,
  ⟨37586503, 37880147, 16822⟩,
  ⟨37880147, 38041173, 9198⟩,
  ⟨38041173, 38176085, 7800⟩,
  ⟨38176085, 38236848, 3502⟩,
  ⟨38236848, 38236849, 0⟩,
  ⟨38236849, 38474335, 13644⟩,
  ⟨38474335, 38774915, 17217⟩,
  ⟨38774915, 38801998, 1573⟩,
  ⟨38801998, 39001585, 11419⟩,
  ⟨39001585, 39001586, 0⟩,
  ⟨39001586, 39077844, 4346⟩,
  ⟨39077844, 39383139, 17566⟩,
  ⟨39383139, 39578038, 11181⟩,
  ⟨39578038, 39690819, 6511⟩,
  ⟨39690819, 39781617, 5172⟩,
  ⟨39781617, 39781618, 0⟩,
  ⟨39781618, 40000903, 12454⟩,
  ⟨40000903, 40313410, 17881⟩,
  ⟨40313410, 40369599, 3232⟩,
  ⟨40369599, 40577250, 11800⟩,
  ⟨40577250, 40577251, 0⟩,
  ⟨40577251, 40628358, 2894⟩,
  ⟨40628358, 40945767, 18130⟩,
  ⟨40945767, 41176992, 13224⟩,
  ⟨41176992, 41265655, 5035⟩,
  ⟨41265655, 41388796, 7017⟩,
  ⟨41388796, 41388797, 0⟩,
  ⟨41388797, 41588042, 11288⟩,
  ⟨41588042, 41912948, 18526⟩,
  ⟨41912948, 42000532, 4910⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins33_verified : checkPrimeBins 18503013 2497253 countBins33 = true := by
  decide +kernel

private def countBins34 : List PrimeBin := [
  ⟨42000532, 42216572, 12337⟩,
  ⟨42216572, 42216573, 0⟩,
  ⟨42216573, 42240392, 1339⟩,
  ⟨42240392, 42570395, 18856⟩,
  ⟨42570395, 42840543, 15352⟩,
  ⟨42840543, 42902976, 3502⟩,
  ⟨42902976, 43060904, 8923⟩,
  ⟨43060904, 43060905, 0⟩,
  ⟨43060905, 43238155, 10127⟩,
  ⟨43238155, 43575953, 19282⟩,
  ⟨43575953, 43697355, 6792⟩,
  ⟨43697355, 43916390, 12407⟩,
  ⟨43916390, 43922123, 315⟩,
  ⟨43922123, 43922124, 0⟩,
  ⟨43922124, 44259486, 19194⟩,
  ⟨44259486, 44571302, 17716⟩,
  ⟨44571302, 44605263, 1981⟩,
  ⟨44605263, 44800566, 11118⟩,
  ⟨44800566, 44800567, 0⟩,
  ⟨44800567, 44953741, 8666⟩,
  ⟨44953741, 45304942, 19984⟩,
  ⟨45304942, 45462729, 9037⟩,
  ⟨45462729, 45658886, 11158⟩,
  ⟨45658886, 45696578, 2118⟩,
  ⟨45696578, 45696579, 0⟩,
  ⟨45696579, 46015596, 18102⟩,
  ⟨46015596, 46371984, 20121⟩,
  ⟨46371984, 46375092, 178⟩,
  ⟨46375092, 46610510, 13355⟩,
  ⟨46610510, 46610511, 0⟩,
  ⟨46610511, 46737397, 7172⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins34_verified : checkPrimeBins 21000266 2368433 countBins34 = true := by
  decide +kernel

private def countBins35 : List PrimeBin := [
  ⟨46737397, 47102532, 20633⟩,
  ⟨47102532, 47299424, 11185⟩,
  ⟨47299424, 47470520, 9637⟩,
  ⟨47470520, 47542721, 4151⟩,
  ⟨47542721, 47542722, 0⟩,
  ⟨47542722, 47841383, 16807⟩,
  ⟨47841383, 48215143, 21073⟩,
  ⟨48215143, 48245413, 1663⟩,
  ⟨48245413, 48493576, 14049⟩,
  ⟨48493576, 48493577, 0⟩,
  ⟨48493577, 48591823, 5552⟩,
  ⟨48591823, 48971446, 21407⟩,
  ⟨48971446, 49210321, 13516⟩,
  ⟨49210321, 49354035, 8093⟩,
  ⟨49354035, 49463448, 6205⟩,
  ⟨49463448, 49463449, 0⟩,
  ⟨49463449, 49739613, 15647⟩,
  ⟨49739613, 50128203, 21958⟩,
  ⟨50128203, 50194529, 3702⟩,
  ⟨50194529, 50452717, 14555⟩,
  ⟨50452717, 50452718, 0⟩,
  ⟨50452718, 50519829, 3809⟩,
  ⟨50519829, 50914515, 22298⟩,
  ⟨50914515, 51198420, 15904⟩,
  ⟨51198420, 51312284, 6399⟩,
  ⟨51312284, 51461772, 8431⟩,
  ⟨51461772, 51461773, 0⟩,
  ⟨51461773, 51713161, 14166⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins35_verified : checkPrimeBins 23368699 2487882 countBins35 = true := by
  decide +kernel

private def countBins36 : List PrimeBin := [
  ⟨51713161, 52117170, 22819⟩,
  ⟨52117170, 52222388, 5902⟩,
  ⟨52222388, 52491008, 15069⟩,
  ⟨52491008, 52491009, 0⟩,
  ⟨52491009, 52524335, 1864⟩,
  ⟨52524335, 52934681, 23131⟩,
  ⟨52934681, 53266836, 18669⟩,
  ⟨53266836, 53348233, 4619⟩,
  ⟨53348233, 53540829, 10714⟩,
  ⟨53540829, 53540830, 0⟩,
  ⟨53540830, 53765016, 12586⟩,
  ⟨53765016, 54185055, 23581⟩,
  ⟨54185055, 54332174, 8219⟩,
  ⟨54332174, 54608375, 15469⟩,
  ⟨54608375, 54611646, 176⟩,
  ⟨54611646, 54611647, 0⟩,
  ⟨54611647, 55035002, 23740⟩,
  ⟨55035002, 55418818, 21542⟩,
  ⟨55418818, 55464962, 2583⟩,
  ⟨55464962, 55703879, 13410⟩,
  ⟨55703879, 55703880, 0⟩,
  ⟨55703880, 55898282, 10913⟩,
  ⟨55898282, 56334987, 24536⟩,
  ⟨56334987, 56527195, 10684⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem countBins36_verified : checkPrimeBins 25856581 2407017 countBins36 = true := by
  decide +kernel

private abbrev CertifiedPrimeBins := { bins : List PrimeBin // ∀ bin ∈ bins, bin.Valid }

private def certifiedPrimeBatches : List CertifiedPrimeBins := [
  ⟨countBins27, checkPrimeBins_sound countBins27_verified⟩,
  ⟨countBins28, checkPrimeBins_sound countBins28_verified⟩,
  ⟨countBins29, checkPrimeBins_sound countBins29_verified⟩,
  ⟨countBins30, checkPrimeBins_sound countBins30_verified⟩,
  ⟨countBins31, checkPrimeBins_sound countBins31_verified⟩,
  ⟨countBins32, checkPrimeBins_sound countBins32_verified⟩,
  ⟨countBins33, checkPrimeBins_sound countBins33_verified⟩,
  ⟨countBins34, checkPrimeBins_sound countBins34_verified⟩,
  ⟨countBins35, checkPrimeBins_sound countBins35_verified⟩,
  ⟨countBins36, checkPrimeBins_sound countBins36_verified⟩]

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
    (7688952, 7743678, 3435),
    (7743678, 7802598, 3687),
    (7802598, 7804175, 89),
    (7804175, 7842731, 2455),
    (7842731, 7842732, 0),
    (7842732, 7865145, 1432),
    (7865145, 7926591, 3863),
    (7926591, 7958651, 2011),
    (7958651, 7988517, 1906),
    (7988517, 7999586, 676),
    (7999586, 7999587, 0),
    (7999587, 8050927, 3196),
    (8050927, 8113824, 3935),
    (8113824, 8117824, 253),
    (8117824, 8159578, 2634),
    (8159578, 8159579, 0),
    (8159579, 8177213, 1094),
    (8177213, 8241097, 4054),
    (8241097, 8280181, 2435),
    (8280181, 8305480, 1596),
    (8305480, 8322770, 1089),
    (8322770, 8322771, 0),
    (8322771, 8370366, 2977),
    (8370366, 8388607, 1146),
    (8388607, 8388608, 0),
    (8388608, 8435759, 2939),
    (8435759, 8445785, 596),
    (8445785, 8489226, 2743),
    (8489226, 8489227, 1),
    (8489227, 8501663, 786),
    (8501663, 8568082, 4180),
    (8568082, 8614701, 2970),
    (8614701, 8635020, 1258),
    (8635020, 8659011, 1521),
    (8659011, 8659012, 0),
    (8659012, 8702481, 2716),
    (8702481, 8770469, 4293),
    (8770469, 8786996, 1041),
    (8786996, 8832192, 2803),
    (8832192, 8832193, 0),
    (8832193, 8838988, 407),
    (8838988, 8908042, 4287),
    (8908042, 8962736, 3427),
    (8962736, 8977636, 931),
    (8977636, 9008836, 1942),
    (9008836, 9008837, 1),
    (9008837, 9047773, 2422),
    (9047773, 9118458, 4379),
    (9118458, 9141991, 1486),
    (9141991, 9189013, 2927),
    (9189013, 9189014, 0),
    (9189014, 9189695, 52),
    (9189695, 9261489, 4508),
    (9261489, 9324832, 3935),
    (9324832, 9333844, 565),
    (9333844, 9372794, 2442),
    (9372794, 9372795, 0),
    (9372795, 9406764, 2102),
    (9406764, 9480254, 4534),
    (9480254, 9511329, 1950),
    (9511329, 9554318, 2660),
    (9554318, 9560250, 381),
    (9560250, 9560251, 0),
    (9560251, 9628961, 4293),
    (9628961, 9701556, 4500),
    (9701556, 9704187, 163),
    (9704187, 9751456, 2960),
    (9751456, 9751457, 1),
    (9751457, 9780000, 1740),
    (9780000, 9856406, 4738),
    (9856406, 9895588, 2433),
    (9895588, 9933409, 2321),
    (9933409, 9946486, 811),
    (9946486, 9946487, 1),
    (9946487, 10011013, 3950),
    (10011013, 10089224, 4891),
    (10089224, 10093500, 264),
    (10093500, 10145416, 3237),
    (10145416, 10145417, 0),
    (10145417, 10168046, 1382),
    (10168046, 10247483, 4881),
    (10247483, 10295370, 2982),
    (10295370, 10327541, 1985),
    (10327541, 10348325, 1268),
    (10348325, 10348326, 0),
    (10348326, 10408224, 3741),
    (10408224, 10489538, 5059),
    (10489538, 10501277, 731),
    (10501277, 10555292, 3348),
    (10555292, 10555293, 0),
    (10555293, 10571487, 1015),
    (10571487, 10654076, 5088),
    (10654076, 10711304, 3591),
    (10711304, 10737310, 1600),
    (10737310, 10766398, 1794),
    (10766398, 10766399, 0),
    (10766399, 10821195, 3342),
    (10821195, 10905735, 5251),
    (10905735, 10925530, 1207),
    (10925530, 10981726, 3482),
    (10981726, 10981727, 0),
    (10981727, 10990936, 552),
    (10990936, 11076802, 5314),
    (11076802, 11144040, 4122),
    (11144040, 11163339, 1214),
    (11163339, 11201361, 2365),
    (11201361, 11201362, 0),
    (11201362, 11250552, 3013),
    (11250552, 11338446, 5389),
    (11338446, 11366922, 1745),
    (11366922, 11425389, 3582),
    (11425389, 11425390, 0),
    (11425390, 11427027, 100),
    (11427027, 11516300, 5480),
    (11516300, 11594261, 4838),
    (11594261, 11606271, 742),
    (11606271, 11653897, 2955),
    (11653897, 11653898, 0),
    (11653898, 11696944, 2629),
    (11696944, 11788326, 5622),
    (11788326, 11826147, 2325),
    (11826147, 11880422, 3331),
    (11880422, 11886975, 389),
    (11886975, 11886976, 0),
    (11886976, 11973237, 5309),
    (11973237, 12062670, 5492),
    (12062670, 12066777, 254),
    (12066777, 12124715, 3523),
    (12124715, 12124716, 0),
    (12124716, 12161048, 2237),
    (12161048, 12256056, 5801),
    (12256056, 12303924, 2950),
    (12303924, 12351806, 2929),
    (12351806, 12367210, 993),
    (12367210, 12367211, 0),
    (12367211, 12448304, 4976),
    (12448304, 12545556, 5914),
    (12545556, 12550003, 268),
    (12550003, 12614555, 3949),
    (12614555, 12614556, 0),
    (12614556, 12643568, 1792),
    (12643568, 12742345, 6069),
    (12742345, 12801003, 3599),
    (12801003, 12841894, 2498),
    (12841894, 12866847, 1542),
    (12866847, 12866848, 0),
    (12866848, 12942221, 4533),
    (12942221, 13043332, 6150),
    (13043332, 13057024, 837),
    (13057024, 13124184, 4033),
    (13124184, 13124185, 0),
    (13124185, 13145233, 1304),
    (13145233, 13247930, 6267),
    (13247930, 13318165, 4288),
    (13318165, 13351429, 2008),
    (13351429, 13386668, 2154),
    (13386668, 13386669, 0),
    (13386669, 13455737, 4182),
    (13455737, 13560859, 6363),
    (13560859, 13584528, 1439),
    (13584528, 13654402, 4278),
    (13654402, 13654403, 0),
    (13654403, 13666803, 769),
    (13666803, 13773574, 6487),
    (13773574, 13856220, 5076),
    (13856220, 13881180, 1516),
    (13881180, 13927491, 2862),
    (13927491, 13927492, 0),
    (13927492, 13989626, 3704),
    (13989626, 14098919, 6635),
    (14098919, 14133345, 2105),
    (14133345, 14206041, 4366),
    (14206041, 14206042, 0),
    (14206042, 14209066, 187),
    (14209066, 14320074, 6776),
    (14320074, 14416012, 5878),
    (14416012, 14431949, 958),
    (14431949, 14490162, 3524),
    (14490162, 14490163, 1),
    (14490163, 14544698, 3287),
    (14544698, 14658328, 6851),
    (14658328, 14704333, 2802),
    (14704333, 14772846, 4181),
    (14772846, 14779966, 445),
    (14779966, 14779967, 0),
    (14779967, 14888258, 6536),
    (14888258, 14998420, 6631),
    (14998420, 15004572, 364),
    (15004572, 15075566, 4292),
    (15075566, 15075567, 0),
    (15075567, 15121795, 2797),
    (15121795, 15239934, 7123),
    (15239934, 15298389, 3565),
    (15298389, 15358995, 3673),
    (15358995, 15377078, 1063),
    (15377078, 15377079, 0),
    (15377079, 15478987, 6100),
    (15478987, 15599916, 7371),
    (15599916, 15604357, 272),
    (15604357, 15684620, 4841),
    (15684620, 15684621, 0),
    (15684621, 15721790, 2259),
    (15721790, 15844616, 7382),
    (15844616, 15916444, 4363),
    (15916444, 15968402, 3144),
    (15968402, 15998313, 1796),
    (15998313, 15998314, 0),
    (15998314, 16093155, 5688),
    (16093155, 16218882, 7582),
    (16218882, 16234773, 934),
    (16234773, 16318280, 5050),
    (16318280, 16318281, 0),
    (16318281, 16345592, 1596),
    (16345592, 16473291, 7688),
    (16473291, 16559469, 5155),
    (16559469, 16601988, 2588),
    (16601988, 16644646, 2585),
    (16644646, 16644647, 0),
    (16644647, 16731691, 5225),
    (16731691, 16777215, 2762),
    (16777215, 16777216, 0),
    (16777216, 16862407, 5132),
    (16862407, 16890659, 1680),
    (16890659, 16977539, 5286),
    (16977539, 16977540, 0),
    (16977540, 16994144, 997),
    (16994144, 17126910, 7987),
    (17126910, 17228473, 6002),
    (17228473, 17260713, 1954),
    (17260713, 17317090, 3414),
    (17317090, 17317091, 0),
    (17317091, 17395562, 4716),
    (17395562, 17531464, 8241),
    (17531464, 17573042, 2512),
    (17573042, 17663432, 5391),
    (17663432, 17663433, 0),
    (17663433, 17668428, 289),
    (17668428, 17806462, 8262),
    (17806462, 17924504, 7021),
    (17924504, 17945574, 1282),
    (17945574, 18016701, 4316),
    (18016701, 18016702, 0),
    (18016702, 18085773, 4059),
    (18085773, 18227068, 8412),
    (18227068, 18282994, 3429),
    (18282994, 18369466, 5151),
    (18369466, 18377036, 445),
    (18377036, 18377037, 0),
    (18377037, 18512977, 8065),
    (18512977, 18648655, 8168),
    (18648655, 18657609, 553),
    (18657609, 18744577, 5181),
    (18744577, 18744578, 0),
    (18744578, 18803371, 3489),
    (18803371, 18950272, 8790),
    (18950272, 19021628, 4220),
    (19021628, 19098321, 4565),
    (19098321, 19119469, 1251),
    (19119469, 19119470, 0),
    (19119470, 19247526, 7622),
    (19247526, 19397897, 9005),
    (19397897, 19402061, 234),
    (19402061, 19501859, 5961),
    (19501859, 19501860, 0),
    (19501860, 19549443, 2803),
    (19549443, 19702173, 9069),
    (19702173, 19790102, 5249),
    (19790102, 19856096, 3958),
    (19856096, 19891897, 2137),
    (19891897, 19891898, 0),
    (19891898, 20011221, 7101),
    (20011221, 20167558, 9306),
    (20167558, 20185905, 1131),
    (20185905, 20289735, 6107),
    (20289735, 20289736, 0),
    (20289736, 20325117, 2099),
    (20325117, 20483906, 9374),
    (20483906, 20589623, 6304),
    (20589623, 20643936, 3213),
    (20643936, 20695530, 3107),
    (20695530, 20695531, 0),
    (20695531, 20805216, 6510),
    (20805216, 20967756, 9608),
    (20967756, 21001416, 1999),
    (21001416, 21109441, 6424),
    (21109441, 21109442, 0),
    (21109442, 21131566, 1308),
    (21131566, 21296656, 9779),
    (21296656, 21421445, 7375),
    (21421445, 21463036, 2501),
    (21463036, 21531630, 4028),
    (21531630, 21531631, 0),
    (21531631, 21630715, 5896),
    (21630715, 21799704, 10030),
    (21799704, 21849874, 2967),
    (21849874, 21962263, 6714),
    (21962263, 21962264, 0),
    (21962264, 21970014, 441),
    (21970014, 22141654, 10101),
    (22141654, 22286872, 8500),
    (22286872, 22314635, 1653),
    (22314635, 22401509, 5110),
    (22401509, 22401510, 0),
    (22401510, 22488968, 5145),
    (22488968, 22664663, 10409),
    (22664663, 22732610, 4041),
    (22732610, 22841730, 6407),
    (22841730, 22849540, 485),
    (22849540, 22849541, 0),
    (22849541, 23020181, 10108),
    (23020181, 23187263, 9846),
    (23187263, 23200026, 723),
    (23200026, 23306531, 6310),
    (23306531, 23306532, 0),
    (23306532, 23381276, 4430),
    (23381276, 23563942, 10737),
    (23563942, 23651009, 5101),
    (23651009, 23748035, 5696),
    (23748035, 23772662, 1451),
    (23772662, 23772663, 0),
    (23772663, 23933566, 9478),
    (23933566, 24120546, 10982),
    (24120546, 24124029, 184),
    (24124029, 24248116, 7351),
    (24248116, 24248117, 0),
    (24248117, 24308987, 3633),
    (24308987, 24498900, 11130),
    (24498900, 24606510, 6324),
    (24606510, 24690297, 4981),
    (24690297, 24733079, 2531),
    (24733079, 24733080, 0),
    (24733080, 24883189, 8767),
    (24883189, 25077588, 11390),
    (25077588, 25098640, 1245),
    (25098640, 25227741, 7508),
    (25227741, 25227742, 0),
    (25227742, 25273506, 2662),
    (25273506, 25470955, 11582),
    (25470955, 25600613, 7597),
    (25600613, 25669946, 4030),
    (25669946, 25732296, 3662),
    (25732296, 25732297, 0),
    (25732297, 25870492, 8158),
    (25870492, 26072605, 11832),
    (26072605, 26112626, 2332),
    (26112626, 26246942, 7845),
    (26246942, 26246943, 0),
    (26246943, 26276297, 1705),
    (26276297, 26481580, 12042),
    (26481580, 26634879, 9020),
    (26634879, 26688467, 3156),
    (26688467, 26771881, 4821),
    (26771881, 26771882, 0),
    (26771882, 26896970, 7324),
    (26896970, 27107102, 12332),
    (27107102, 27167577, 3549),
    (27167577, 27307319, 8096),
    (27307319, 27307320, 0),
    (27307320, 27318876, 656),
    (27318876, 27532304, 12463),
    (27532304, 27710928, 10452),
    (27710928, 27747400, 2182),
    (27747400, 27853466, 6099),
    (27853466, 27853467, 0),
    (27853467, 27964176, 6504),
    (27964176, 28182646, 12723),
    (28182646, 28265147, 4828),
    (28265147, 28402822, 8031),
    (28402822, 28410536, 445),
    (28410536, 28410537, 0),
    (28410537, 28624719, 12504),
    (28624719, 28830450, 11936),
    (28830450, 28848349, 1020),
    (28848349, 28978747, 7592),
    (28978747, 28978748, 0),
    (28978748, 29073726, 5509),
    (29073726, 29300864, 13208),
    (29300864, 29407060, 6210),
    (29407060, 29529777, 7082),
    (29529777, 29558322, 1664),
    (29558322, 29558323, 0),
    (29558323, 29760478, 11766),
    (29760478, 29992981, 13581),
    (29992981, 29995201, 132),
    (29995201, 30149489, 9039),
    (30149489, 30149490, 0),
    (30149490, 30227301, 4519),
    (30227301, 30463451, 13667),
    (30463451, 30595106, 7687),
    (30595106, 30701446, 6225),
    (30701446, 30752479, 2941),
    (30752479, 30752480, 0),
    (30752480, 30941301, 10970),
    (30941301, 31183029, 13870),
    (31183029, 31207008, 1405),
    (31207008, 31367529, 9319),
    (31367529, 31367530, 0),
    (31367530, 31426646, 3420),
    (31426646, 31672166, 14168),
    (31672166, 31831149, 9200),
    (31831149, 31919604, 5142),
    (31919604, 31994880, 4366),
    (31994880, 31994881, 0),
    (31994881, 32168975, 10073),
    (32168975, 32420295, 14536),
    (32420295, 32467772, 2735),
    (32467772, 32634778, 9717),
    (32634778, 32634779, 0),
    (32634779, 32673578, 2219),
    (32673578, 32928840, 14718),
    (32928840, 33117128, 10878),
    (33117128, 33186096, 3997),
    (33186096, 33287474, 5877),
    (33287474, 33287475, 0),
    (33287475, 33445362, 9163),
    (33445362, 33554431, 6258),
    (33554431, 33554432, 0),
    (33554432, 33706653, 8774),
    (33706653, 33779471, 4239),
    (33779471, 33953224, 9987),
    (33953224, 33953225, 0),
    (33953225, 33969986, 953),
    (33969986, 34235376, 15172),
    (34235376, 34455060, 12587),
    (34455060, 34502839, 2766),
    (34502839, 34632289, 7467),
    (34632289, 34632290, 0),
    (34632290, 34772392, 7987),
    (34772392, 35044051, 15654),
    (35044051, 35144162, 5741),
    (35144162, 35317832, 10025),
    (35317832, 35324935, 409),
    (35324935, 35324936, 0),
    (35324936, 35593752, 15466),
    (35593752, 35847046, 14581),
    (35847046, 35871828, 1408),
    (35871828, 36031434, 9201),
    (36031434, 36031435, 0),
    (36031435, 36152076, 6919),
    (36152076, 36434514, 16215),
    (36434514, 36563987, 7446),
    (36563987, 36719158, 8862),
    (36719158, 36752063, 1876),
    (36752063, 36752064, 0),
    (36752064, 37006026, 14563),
    (37006026, 37295135, 16602),
    (37295135, 37295267, 7),
    (37295267, 37487105, 11012),
    (37487105, 37487106, 0),
    (37487106, 37586503, 5697),
    (37586503, 37880147, 16822),
    (37880147, 38041173, 9198),
    (38041173, 38176085, 7800),
    (38176085, 38236848, 3502),
    (38236848, 38236849, 0),
    (38236849, 38474335, 13644),
    (38474335, 38774915, 17217),
    (38774915, 38801998, 1573),
    (38801998, 39001585, 11419),
    (39001585, 39001586, 0),
    (39001586, 39077844, 4346),
    (39077844, 39383139, 17566),
    (39383139, 39578038, 11181),
    (39578038, 39690819, 6511),
    (39690819, 39781617, 5172),
    (39781617, 39781618, 0),
    (39781618, 40000903, 12454),
    (40000903, 40313410, 17881),
    (40313410, 40369599, 3232),
    (40369599, 40577250, 11800),
    (40577250, 40577251, 0),
    (40577251, 40628358, 2894),
    (40628358, 40945767, 18130),
    (40945767, 41176992, 13224),
    (41176992, 41265655, 5035),
    (41265655, 41388796, 7017),
    (41388796, 41388797, 0),
    (41388797, 41588042, 11288),
    (41588042, 41912948, 18526),
    (41912948, 42000532, 4910),
    (42000532, 42216572, 12337),
    (42216572, 42216573, 0),
    (42216573, 42240392, 1339),
    (42240392, 42570395, 18856),
    (42570395, 42840543, 15352),
    (42840543, 42902976, 3502),
    (42902976, 43060904, 8923),
    (43060904, 43060905, 0),
    (43060905, 43238155, 10127),
    (43238155, 43575953, 19282),
    (43575953, 43697355, 6792),
    (43697355, 43916390, 12407),
    (43916390, 43922123, 315),
    (43922123, 43922124, 0),
    (43922124, 44259486, 19194),
    (44259486, 44571302, 17716),
    (44571302, 44605263, 1981),
    (44605263, 44800566, 11118),
    (44800566, 44800567, 0),
    (44800567, 44953741, 8666),
    (44953741, 45304942, 19984),
    (45304942, 45462729, 9037),
    (45462729, 45658886, 11158),
    (45658886, 45696578, 2118),
    (45696578, 45696579, 0),
    (45696579, 46015596, 18102),
    (46015596, 46371984, 20121),
    (46371984, 46375092, 178),
    (46375092, 46610510, 13355),
    (46610510, 46610511, 0),
    (46610511, 46737397, 7172),
    (46737397, 47102532, 20633),
    (47102532, 47299424, 11185),
    (47299424, 47470520, 9637),
    (47470520, 47542721, 4151),
    (47542721, 47542722, 0),
    (47542722, 47841383, 16807),
    (47841383, 48215143, 21073),
    (48215143, 48245413, 1663),
    (48245413, 48493576, 14049),
    (48493576, 48493577, 0),
    (48493577, 48591823, 5552),
    (48591823, 48971446, 21407),
    (48971446, 49210321, 13516),
    (49210321, 49354035, 8093),
    (49354035, 49463448, 6205),
    (49463448, 49463449, 0),
    (49463449, 49739613, 15647),
    (49739613, 50128203, 21958),
    (50128203, 50194529, 3702),
    (50194529, 50452717, 14555),
    (50452717, 50452718, 0),
    (50452718, 50519829, 3809),
    (50519829, 50914515, 22298),
    (50914515, 51198420, 15904),
    (51198420, 51312284, 6399),
    (51312284, 51461772, 8431),
    (51461772, 51461773, 0),
    (51461773, 51713161, 14166),
    (51713161, 52117170, 22819),
    (52117170, 52222388, 5902),
    (52222388, 52491008, 15069),
    (52491008, 52491009, 0),
    (52491009, 52524335, 1864),
    (52524335, 52934681, 23131),
    (52934681, 53266836, 18669),
    (53266836, 53348233, 4619),
    (53348233, 53540829, 10714),
    (53540829, 53540830, 0),
    (53540830, 53765016, 12586),
    (53765016, 54185055, 23581),
    (54185055, 54332174, 8219),
    (54332174, 54608375, 15469),
    (54608375, 54611646, 176),
    (54611646, 54611647, 0),
    (54611647, 55035002, 23740),
    (55035002, 55418818, 21542),
    (55418818, 55464962, 2583),
    (55464962, 55703879, 13410),
    (55703879, 55703880, 0),
    (55703880, 55898282, 10913),
    (55898282, 56334987, 24536),
    (56334987, 56527195, 10684)
  ] := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem solution (a b c : ℕ) (h : (a, b, c) ∈
  ([
    (7688952, 7743678, 3435),
    (7743678, 7802598, 3687),
    (7802598, 7804175, 89),
    (7804175, 7842731, 2455),
    (7842731, 7842732, 0),
    (7842732, 7865145, 1432),
    (7865145, 7926591, 3863),
    (7926591, 7958651, 2011),
    (7958651, 7988517, 1906),
    (7988517, 7999586, 676),
    (7999586, 7999587, 0),
    (7999587, 8050927, 3196),
    (8050927, 8113824, 3935),
    (8113824, 8117824, 253),
    (8117824, 8159578, 2634),
    (8159578, 8159579, 0),
    (8159579, 8177213, 1094),
    (8177213, 8241097, 4054),
    (8241097, 8280181, 2435),
    (8280181, 8305480, 1596),
    (8305480, 8322770, 1089),
    (8322770, 8322771, 0),
    (8322771, 8370366, 2977),
    (8370366, 8388607, 1146),
    (8388607, 8388608, 0),
    (8388608, 8435759, 2939),
    (8435759, 8445785, 596),
    (8445785, 8489226, 2743),
    (8489226, 8489227, 1),
    (8489227, 8501663, 786),
    (8501663, 8568082, 4180),
    (8568082, 8614701, 2970),
    (8614701, 8635020, 1258),
    (8635020, 8659011, 1521),
    (8659011, 8659012, 0),
    (8659012, 8702481, 2716),
    (8702481, 8770469, 4293),
    (8770469, 8786996, 1041),
    (8786996, 8832192, 2803),
    (8832192, 8832193, 0),
    (8832193, 8838988, 407),
    (8838988, 8908042, 4287),
    (8908042, 8962736, 3427),
    (8962736, 8977636, 931),
    (8977636, 9008836, 1942),
    (9008836, 9008837, 1),
    (9008837, 9047773, 2422),
    (9047773, 9118458, 4379),
    (9118458, 9141991, 1486),
    (9141991, 9189013, 2927),
    (9189013, 9189014, 0),
    (9189014, 9189695, 52),
    (9189695, 9261489, 4508),
    (9261489, 9324832, 3935),
    (9324832, 9333844, 565),
    (9333844, 9372794, 2442),
    (9372794, 9372795, 0),
    (9372795, 9406764, 2102),
    (9406764, 9480254, 4534),
    (9480254, 9511329, 1950),
    (9511329, 9554318, 2660),
    (9554318, 9560250, 381),
    (9560250, 9560251, 0),
    (9560251, 9628961, 4293),
    (9628961, 9701556, 4500),
    (9701556, 9704187, 163),
    (9704187, 9751456, 2960),
    (9751456, 9751457, 1),
    (9751457, 9780000, 1740),
    (9780000, 9856406, 4738),
    (9856406, 9895588, 2433),
    (9895588, 9933409, 2321),
    (9933409, 9946486, 811),
    (9946486, 9946487, 1),
    (9946487, 10011013, 3950),
    (10011013, 10089224, 4891),
    (10089224, 10093500, 264),
    (10093500, 10145416, 3237),
    (10145416, 10145417, 0),
    (10145417, 10168046, 1382),
    (10168046, 10247483, 4881),
    (10247483, 10295370, 2982),
    (10295370, 10327541, 1985),
    (10327541, 10348325, 1268),
    (10348325, 10348326, 0),
    (10348326, 10408224, 3741),
    (10408224, 10489538, 5059),
    (10489538, 10501277, 731),
    (10501277, 10555292, 3348),
    (10555292, 10555293, 0),
    (10555293, 10571487, 1015),
    (10571487, 10654076, 5088),
    (10654076, 10711304, 3591),
    (10711304, 10737310, 1600),
    (10737310, 10766398, 1794),
    (10766398, 10766399, 0),
    (10766399, 10821195, 3342),
    (10821195, 10905735, 5251),
    (10905735, 10925530, 1207),
    (10925530, 10981726, 3482),
    (10981726, 10981727, 0),
    (10981727, 10990936, 552),
    (10990936, 11076802, 5314),
    (11076802, 11144040, 4122),
    (11144040, 11163339, 1214),
    (11163339, 11201361, 2365),
    (11201361, 11201362, 0),
    (11201362, 11250552, 3013),
    (11250552, 11338446, 5389),
    (11338446, 11366922, 1745),
    (11366922, 11425389, 3582),
    (11425389, 11425390, 0),
    (11425390, 11427027, 100),
    (11427027, 11516300, 5480),
    (11516300, 11594261, 4838),
    (11594261, 11606271, 742),
    (11606271, 11653897, 2955),
    (11653897, 11653898, 0),
    (11653898, 11696944, 2629),
    (11696944, 11788326, 5622),
    (11788326, 11826147, 2325),
    (11826147, 11880422, 3331),
    (11880422, 11886975, 389),
    (11886975, 11886976, 0),
    (11886976, 11973237, 5309),
    (11973237, 12062670, 5492),
    (12062670, 12066777, 254),
    (12066777, 12124715, 3523),
    (12124715, 12124716, 0),
    (12124716, 12161048, 2237),
    (12161048, 12256056, 5801),
    (12256056, 12303924, 2950),
    (12303924, 12351806, 2929),
    (12351806, 12367210, 993),
    (12367210, 12367211, 0),
    (12367211, 12448304, 4976),
    (12448304, 12545556, 5914),
    (12545556, 12550003, 268),
    (12550003, 12614555, 3949),
    (12614555, 12614556, 0),
    (12614556, 12643568, 1792),
    (12643568, 12742345, 6069),
    (12742345, 12801003, 3599),
    (12801003, 12841894, 2498),
    (12841894, 12866847, 1542),
    (12866847, 12866848, 0),
    (12866848, 12942221, 4533),
    (12942221, 13043332, 6150),
    (13043332, 13057024, 837),
    (13057024, 13124184, 4033),
    (13124184, 13124185, 0),
    (13124185, 13145233, 1304),
    (13145233, 13247930, 6267),
    (13247930, 13318165, 4288),
    (13318165, 13351429, 2008),
    (13351429, 13386668, 2154),
    (13386668, 13386669, 0),
    (13386669, 13455737, 4182),
    (13455737, 13560859, 6363),
    (13560859, 13584528, 1439),
    (13584528, 13654402, 4278),
    (13654402, 13654403, 0),
    (13654403, 13666803, 769),
    (13666803, 13773574, 6487),
    (13773574, 13856220, 5076),
    (13856220, 13881180, 1516),
    (13881180, 13927491, 2862),
    (13927491, 13927492, 0),
    (13927492, 13989626, 3704),
    (13989626, 14098919, 6635),
    (14098919, 14133345, 2105),
    (14133345, 14206041, 4366),
    (14206041, 14206042, 0),
    (14206042, 14209066, 187),
    (14209066, 14320074, 6776),
    (14320074, 14416012, 5878),
    (14416012, 14431949, 958),
    (14431949, 14490162, 3524),
    (14490162, 14490163, 1),
    (14490163, 14544698, 3287),
    (14544698, 14658328, 6851),
    (14658328, 14704333, 2802),
    (14704333, 14772846, 4181),
    (14772846, 14779966, 445),
    (14779966, 14779967, 0),
    (14779967, 14888258, 6536),
    (14888258, 14998420, 6631),
    (14998420, 15004572, 364),
    (15004572, 15075566, 4292),
    (15075566, 15075567, 0),
    (15075567, 15121795, 2797),
    (15121795, 15239934, 7123),
    (15239934, 15298389, 3565),
    (15298389, 15358995, 3673),
    (15358995, 15377078, 1063),
    (15377078, 15377079, 0),
    (15377079, 15478987, 6100),
    (15478987, 15599916, 7371),
    (15599916, 15604357, 272),
    (15604357, 15684620, 4841),
    (15684620, 15684621, 0),
    (15684621, 15721790, 2259),
    (15721790, 15844616, 7382),
    (15844616, 15916444, 4363),
    (15916444, 15968402, 3144),
    (15968402, 15998313, 1796),
    (15998313, 15998314, 0),
    (15998314, 16093155, 5688),
    (16093155, 16218882, 7582),
    (16218882, 16234773, 934),
    (16234773, 16318280, 5050),
    (16318280, 16318281, 0),
    (16318281, 16345592, 1596),
    (16345592, 16473291, 7688),
    (16473291, 16559469, 5155),
    (16559469, 16601988, 2588),
    (16601988, 16644646, 2585),
    (16644646, 16644647, 0),
    (16644647, 16731691, 5225),
    (16731691, 16777215, 2762),
    (16777215, 16777216, 0),
    (16777216, 16862407, 5132),
    (16862407, 16890659, 1680),
    (16890659, 16977539, 5286),
    (16977539, 16977540, 0),
    (16977540, 16994144, 997),
    (16994144, 17126910, 7987),
    (17126910, 17228473, 6002),
    (17228473, 17260713, 1954),
    (17260713, 17317090, 3414),
    (17317090, 17317091, 0),
    (17317091, 17395562, 4716),
    (17395562, 17531464, 8241),
    (17531464, 17573042, 2512),
    (17573042, 17663432, 5391),
    (17663432, 17663433, 0),
    (17663433, 17668428, 289),
    (17668428, 17806462, 8262),
    (17806462, 17924504, 7021),
    (17924504, 17945574, 1282),
    (17945574, 18016701, 4316),
    (18016701, 18016702, 0),
    (18016702, 18085773, 4059),
    (18085773, 18227068, 8412),
    (18227068, 18282994, 3429),
    (18282994, 18369466, 5151),
    (18369466, 18377036, 445),
    (18377036, 18377037, 0),
    (18377037, 18512977, 8065),
    (18512977, 18648655, 8168),
    (18648655, 18657609, 553),
    (18657609, 18744577, 5181),
    (18744577, 18744578, 0),
    (18744578, 18803371, 3489),
    (18803371, 18950272, 8790),
    (18950272, 19021628, 4220),
    (19021628, 19098321, 4565),
    (19098321, 19119469, 1251),
    (19119469, 19119470, 0),
    (19119470, 19247526, 7622),
    (19247526, 19397897, 9005),
    (19397897, 19402061, 234),
    (19402061, 19501859, 5961),
    (19501859, 19501860, 0),
    (19501860, 19549443, 2803),
    (19549443, 19702173, 9069),
    (19702173, 19790102, 5249),
    (19790102, 19856096, 3958),
    (19856096, 19891897, 2137),
    (19891897, 19891898, 0),
    (19891898, 20011221, 7101),
    (20011221, 20167558, 9306),
    (20167558, 20185905, 1131),
    (20185905, 20289735, 6107),
    (20289735, 20289736, 0),
    (20289736, 20325117, 2099),
    (20325117, 20483906, 9374),
    (20483906, 20589623, 6304),
    (20589623, 20643936, 3213),
    (20643936, 20695530, 3107),
    (20695530, 20695531, 0),
    (20695531, 20805216, 6510),
    (20805216, 20967756, 9608),
    (20967756, 21001416, 1999),
    (21001416, 21109441, 6424),
    (21109441, 21109442, 0),
    (21109442, 21131566, 1308),
    (21131566, 21296656, 9779),
    (21296656, 21421445, 7375),
    (21421445, 21463036, 2501),
    (21463036, 21531630, 4028),
    (21531630, 21531631, 0),
    (21531631, 21630715, 5896),
    (21630715, 21799704, 10030),
    (21799704, 21849874, 2967),
    (21849874, 21962263, 6714),
    (21962263, 21962264, 0),
    (21962264, 21970014, 441),
    (21970014, 22141654, 10101),
    (22141654, 22286872, 8500),
    (22286872, 22314635, 1653),
    (22314635, 22401509, 5110),
    (22401509, 22401510, 0),
    (22401510, 22488968, 5145),
    (22488968, 22664663, 10409),
    (22664663, 22732610, 4041),
    (22732610, 22841730, 6407),
    (22841730, 22849540, 485),
    (22849540, 22849541, 0),
    (22849541, 23020181, 10108),
    (23020181, 23187263, 9846),
    (23187263, 23200026, 723),
    (23200026, 23306531, 6310),
    (23306531, 23306532, 0),
    (23306532, 23381276, 4430),
    (23381276, 23563942, 10737),
    (23563942, 23651009, 5101),
    (23651009, 23748035, 5696),
    (23748035, 23772662, 1451),
    (23772662, 23772663, 0),
    (23772663, 23933566, 9478),
    (23933566, 24120546, 10982),
    (24120546, 24124029, 184),
    (24124029, 24248116, 7351),
    (24248116, 24248117, 0),
    (24248117, 24308987, 3633),
    (24308987, 24498900, 11130),
    (24498900, 24606510, 6324),
    (24606510, 24690297, 4981),
    (24690297, 24733079, 2531),
    (24733079, 24733080, 0),
    (24733080, 24883189, 8767),
    (24883189, 25077588, 11390),
    (25077588, 25098640, 1245),
    (25098640, 25227741, 7508),
    (25227741, 25227742, 0),
    (25227742, 25273506, 2662),
    (25273506, 25470955, 11582),
    (25470955, 25600613, 7597),
    (25600613, 25669946, 4030),
    (25669946, 25732296, 3662),
    (25732296, 25732297, 0),
    (25732297, 25870492, 8158),
    (25870492, 26072605, 11832),
    (26072605, 26112626, 2332),
    (26112626, 26246942, 7845),
    (26246942, 26246943, 0),
    (26246943, 26276297, 1705),
    (26276297, 26481580, 12042),
    (26481580, 26634879, 9020),
    (26634879, 26688467, 3156),
    (26688467, 26771881, 4821),
    (26771881, 26771882, 0),
    (26771882, 26896970, 7324),
    (26896970, 27107102, 12332),
    (27107102, 27167577, 3549),
    (27167577, 27307319, 8096),
    (27307319, 27307320, 0),
    (27307320, 27318876, 656),
    (27318876, 27532304, 12463),
    (27532304, 27710928, 10452),
    (27710928, 27747400, 2182),
    (27747400, 27853466, 6099),
    (27853466, 27853467, 0),
    (27853467, 27964176, 6504),
    (27964176, 28182646, 12723),
    (28182646, 28265147, 4828),
    (28265147, 28402822, 8031),
    (28402822, 28410536, 445),
    (28410536, 28410537, 0),
    (28410537, 28624719, 12504),
    (28624719, 28830450, 11936),
    (28830450, 28848349, 1020),
    (28848349, 28978747, 7592),
    (28978747, 28978748, 0),
    (28978748, 29073726, 5509),
    (29073726, 29300864, 13208),
    (29300864, 29407060, 6210),
    (29407060, 29529777, 7082),
    (29529777, 29558322, 1664),
    (29558322, 29558323, 0),
    (29558323, 29760478, 11766),
    (29760478, 29992981, 13581),
    (29992981, 29995201, 132),
    (29995201, 30149489, 9039),
    (30149489, 30149490, 0),
    (30149490, 30227301, 4519),
    (30227301, 30463451, 13667),
    (30463451, 30595106, 7687),
    (30595106, 30701446, 6225),
    (30701446, 30752479, 2941),
    (30752479, 30752480, 0),
    (30752480, 30941301, 10970),
    (30941301, 31183029, 13870),
    (31183029, 31207008, 1405),
    (31207008, 31367529, 9319),
    (31367529, 31367530, 0),
    (31367530, 31426646, 3420),
    (31426646, 31672166, 14168),
    (31672166, 31831149, 9200),
    (31831149, 31919604, 5142),
    (31919604, 31994880, 4366),
    (31994880, 31994881, 0),
    (31994881, 32168975, 10073),
    (32168975, 32420295, 14536),
    (32420295, 32467772, 2735),
    (32467772, 32634778, 9717),
    (32634778, 32634779, 0),
    (32634779, 32673578, 2219),
    (32673578, 32928840, 14718),
    (32928840, 33117128, 10878),
    (33117128, 33186096, 3997),
    (33186096, 33287474, 5877),
    (33287474, 33287475, 0),
    (33287475, 33445362, 9163),
    (33445362, 33554431, 6258),
    (33554431, 33554432, 0),
    (33554432, 33706653, 8774),
    (33706653, 33779471, 4239),
    (33779471, 33953224, 9987),
    (33953224, 33953225, 0),
    (33953225, 33969986, 953),
    (33969986, 34235376, 15172),
    (34235376, 34455060, 12587),
    (34455060, 34502839, 2766),
    (34502839, 34632289, 7467),
    (34632289, 34632290, 0),
    (34632290, 34772392, 7987),
    (34772392, 35044051, 15654),
    (35044051, 35144162, 5741),
    (35144162, 35317832, 10025),
    (35317832, 35324935, 409),
    (35324935, 35324936, 0),
    (35324936, 35593752, 15466),
    (35593752, 35847046, 14581),
    (35847046, 35871828, 1408),
    (35871828, 36031434, 9201),
    (36031434, 36031435, 0),
    (36031435, 36152076, 6919),
    (36152076, 36434514, 16215),
    (36434514, 36563987, 7446),
    (36563987, 36719158, 8862),
    (36719158, 36752063, 1876),
    (36752063, 36752064, 0),
    (36752064, 37006026, 14563),
    (37006026, 37295135, 16602),
    (37295135, 37295267, 7),
    (37295267, 37487105, 11012),
    (37487105, 37487106, 0),
    (37487106, 37586503, 5697),
    (37586503, 37880147, 16822),
    (37880147, 38041173, 9198),
    (38041173, 38176085, 7800),
    (38176085, 38236848, 3502),
    (38236848, 38236849, 0),
    (38236849, 38474335, 13644),
    (38474335, 38774915, 17217),
    (38774915, 38801998, 1573),
    (38801998, 39001585, 11419),
    (39001585, 39001586, 0),
    (39001586, 39077844, 4346),
    (39077844, 39383139, 17566),
    (39383139, 39578038, 11181),
    (39578038, 39690819, 6511),
    (39690819, 39781617, 5172),
    (39781617, 39781618, 0),
    (39781618, 40000903, 12454),
    (40000903, 40313410, 17881),
    (40313410, 40369599, 3232),
    (40369599, 40577250, 11800),
    (40577250, 40577251, 0),
    (40577251, 40628358, 2894),
    (40628358, 40945767, 18130),
    (40945767, 41176992, 13224),
    (41176992, 41265655, 5035),
    (41265655, 41388796, 7017),
    (41388796, 41388797, 0),
    (41388797, 41588042, 11288),
    (41588042, 41912948, 18526),
    (41912948, 42000532, 4910),
    (42000532, 42216572, 12337),
    (42216572, 42216573, 0),
    (42216573, 42240392, 1339),
    (42240392, 42570395, 18856),
    (42570395, 42840543, 15352),
    (42840543, 42902976, 3502),
    (42902976, 43060904, 8923),
    (43060904, 43060905, 0),
    (43060905, 43238155, 10127),
    (43238155, 43575953, 19282),
    (43575953, 43697355, 6792),
    (43697355, 43916390, 12407),
    (43916390, 43922123, 315),
    (43922123, 43922124, 0),
    (43922124, 44259486, 19194),
    (44259486, 44571302, 17716),
    (44571302, 44605263, 1981),
    (44605263, 44800566, 11118),
    (44800566, 44800567, 0),
    (44800567, 44953741, 8666),
    (44953741, 45304942, 19984),
    (45304942, 45462729, 9037),
    (45462729, 45658886, 11158),
    (45658886, 45696578, 2118),
    (45696578, 45696579, 0),
    (45696579, 46015596, 18102),
    (46015596, 46371984, 20121),
    (46371984, 46375092, 178),
    (46375092, 46610510, 13355),
    (46610510, 46610511, 0),
    (46610511, 46737397, 7172),
    (46737397, 47102532, 20633),
    (47102532, 47299424, 11185),
    (47299424, 47470520, 9637),
    (47470520, 47542721, 4151),
    (47542721, 47542722, 0),
    (47542722, 47841383, 16807),
    (47841383, 48215143, 21073),
    (48215143, 48245413, 1663),
    (48245413, 48493576, 14049),
    (48493576, 48493577, 0),
    (48493577, 48591823, 5552),
    (48591823, 48971446, 21407),
    (48971446, 49210321, 13516),
    (49210321, 49354035, 8093),
    (49354035, 49463448, 6205),
    (49463448, 49463449, 0),
    (49463449, 49739613, 15647),
    (49739613, 50128203, 21958),
    (50128203, 50194529, 3702),
    (50194529, 50452717, 14555),
    (50452717, 50452718, 0),
    (50452718, 50519829, 3809),
    (50519829, 50914515, 22298),
    (50914515, 51198420, 15904),
    (51198420, 51312284, 6399),
    (51312284, 51461772, 8431),
    (51461772, 51461773, 0),
    (51461773, 51713161, 14166),
    (51713161, 52117170, 22819),
    (52117170, 52222388, 5902),
    (52222388, 52491008, 15069),
    (52491008, 52491009, 0),
    (52491009, 52524335, 1864),
    (52524335, 52934681, 23131),
    (52934681, 53266836, 18669),
    (53266836, 53348233, 4619),
    (53348233, 53540829, 10714),
    (53540829, 53540830, 0),
    (53540830, 53765016, 12586),
    (53765016, 54185055, 23581),
    (54185055, 54332174, 8219),
    (54332174, 54608375, 15469),
    (54608375, 54611646, 176),
    (54611646, 54611647, 0),
    (54611647, 55035002, 23740),
    (55035002, 55418818, 21542),
    (55418818, 55464962, 2583),
    (55464962, 55703879, 13410),
    (55703879, 55703880, 0),
    (55703880, 55898282, 10913),
    (55898282, 56334987, 24536),
    (56334987, 56527195, 10684)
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
