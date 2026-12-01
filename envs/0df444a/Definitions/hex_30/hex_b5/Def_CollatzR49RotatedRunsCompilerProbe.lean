-- Prove2me | Definitions.hex_30.hex_b5.Def_CollatzR49RotatedRunsCompilerProbe
-- name    : CollatzR49RotatedRunsCompilerProbe
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-30T15:57:03.451658+00:00
-- url     : https://prove2.me/theorems/30b57747-b9cb-5434-ad38-bbd1e7bdf484
-- title:
--   Literal rotated run words and marked native paths
-- statement:
--   Rotating the ordered run blocks gives the literal valley and peak words and preserves both clocks. The clock sum identities accompany native paths anchored on the marked original lap.
-- source:
--   https://github.com/xiangyazi24/ask-gpt-git/blob/ead1941ef/drops/Q17039-db2067ae.md

import Mathlib.Data.List.Rotate
import Mathlib.Algebra.BigOperators.Fin
import Definitions.hex_f2.hex_20.Def_CollatzR49PhaseOneCompilerProbeR2

open scoped BigOperators

namespace CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

def runBlockAt {r : ℕ} (b : Runs r) (i : Fin r) : List Gap :=
  runBlock (b.a i) (b.c i)

def runBlocks {r : ℕ} (b : Runs r) : List (List Gap) :=
  (List.finRange r).map (runBlockAt b)

def valleyWord {r : ℕ} (b : Runs r) (i : Fin r) : List Gap :=
  ((runBlocks b).rotate i.val).flatten

def peakWord {r : ℕ} (b : Runs r) (i : Fin r) : List Gap :=
  (valleyWord b i).drop (b.a i) ++
    (valleyWord b i).take (b.a i)

def runIndex {r : ℕ} (i : Fin r) (k : ℕ) : Fin r :=
  ⟨(i.val + k) % r,
    Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

theorem runIndex_zero {r : ℕ} (i : Fin r) :
    runIndex i 0 = i := by
  apply Fin.ext
  change (i.val + 0) % r = i.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]

theorem runIndex_period {r : ℕ} (i : Fin r) :
    runIndex i r = i := by
  apply Fin.ext
  change (i.val + r) % r = i.val
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

theorem runIndex_next {r : ℕ} (i : Fin r) (k : ℕ) :
    runIndex (next i) k = runIndex i (k+1) := by
  apply Fin.ext
  change (((i.val+1) % r) + k) % r =
    (i.val+(k+1)) % r
  have he : i.val+1+k = i.val+(k+1) := by omega
  rw [Nat.mod_add_mod, he]

theorem runBlocks_length {r : ℕ} (b : Runs r) :
    (runBlocks b).length = r := by
  simp [runBlocks]

theorem runBlocks_flatten {r : ℕ} (b : Runs r) :
    (runBlocks b).flatten = b.word := by
  rfl

theorem rotated_finRange_order {r : ℕ} (i : Fin r) :
    (List.finRange r).rotate i.val =
      List.ofFn (fun j : Fin r => runIndex i j.val) := by
  apply List.ext_getElem
  · simp [List.length_rotate]
  · intro j hj₁ hj₂
    apply Fin.ext
    simp only [List.getElem_rotate, List.getElem_finRange,
      List.getElem_ofFn, Fin.val_cast, Fin.val_mk,
      List.length_finRange, runIndex]
    exact congrArg (fun k : ℕ => k % r) (Nat.add_comm j i.val)

theorem rotated_runBlocks_order {r : ℕ} (b : Runs r) (i : Fin r) :
    (runBlocks b).rotate i.val =
      List.ofFn (fun j : Fin r =>
        runBlockAt b (runIndex i j.val)) := by
  unfold runBlocks
  rw [← List.map_rotate, rotated_finRange_order, List.map_ofFn] <;> rfl

theorem valleyWord_order {r : ℕ} (b : Runs r) (i : Fin r) :
    valleyWord b i =
      (List.ofFn (fun j : Fin r =>
        runBlock (b.a (runIndex i j.val)) (b.c (runIndex i j.val)))).flatten := by
  unfold valleyWord
  rw [rotated_runBlocks_order] <;> rfl

theorem valleyWord_eq_word_at_zero {r : ℕ} (b : Runs r)
    (i : Fin r) (hi : i.val = 0) :
    valleyWord b i = b.word := by
  simp only [valleyWord, hi, List.rotate_zero, runBlocks_flatten]

def runArcWord {r : ℕ} (b : Runs r) : ℕ → Fin r → List Gap
  | 0, _ => []
  | k+1, i => runBlockAt b i ++ runArcWord b k (next i)

theorem runArcWord_order {r : ℕ} (b : Runs r)
    (k : ℕ) (i : Fin r) :
    runArcWord b k i =
      (List.ofFn (fun j : Fin k =>
        runBlockAt b (runIndex i j.val))).flatten := by
  induction k generalizing i with
  | zero =>
    simp only [runArcWord, List.ofFn_zero, List.flatten_nil]
  | succ k ih =>
    simp only [runArcWord, List.ofFn_succ, List.flatten_cons,
      ih, Fin.val_zero, runIndex_zero, Fin.val_succ, runIndex_next]

theorem valleyWord_eq_arc {r : ℕ} (b : Runs r) (i : Fin r) :
    valleyWord b i = runArcWord b r i := by
  unfold valleyWord
  rw [rotated_runBlocks_order, runArcWord_order]

def valleyTail {r : ℕ} (b : Runs r) (i : Fin r) : List Gap :=
  List.replicate (b.c i) Gap.two ++
    runArcWord b (r-1) (next i)

def peakTail {r : ℕ} (b : Runs r) (i : Fin r) : List Gap :=
  runArcWord b (r-1) (next i) ++
    List.replicate (b.a i) Gap.one

theorem valleyWord_literal {r : ℕ} (b : Runs r) (i : Fin r) :
    valleyWord b i =
      List.replicate (b.a i) Gap.one ++ valleyTail b i := by
  have hr : r = (r-1)+1 := by
    have hi := i.isLt
    omega
  calc
    valleyWord b i = runArcWord b r i := valleyWord_eq_arc b i
    _ = runArcWord b ((r-1)+1) i :=
      congrArg (fun k => runArcWord b k i) hr
    _ = List.replicate (b.a i) Gap.one ++ valleyTail b i := by
      simp only [runArcWord, runBlockAt, runBlock, valleyTail,
        List.append_assoc]

theorem valleyWord_take {r : ℕ} (b : Runs r) (i : Fin r) :
    (valleyWord b i).take (b.a i) =
      List.replicate (b.a i) Gap.one := by
  rw [valleyWord_literal]
  exact List.take_left' List.length_replicate

theorem valleyWord_drop {r : ℕ} (b : Runs r) (i : Fin r) :
    (valleyWord b i).drop (b.a i) = valleyTail b i := by
  rw [valleyWord_literal]
  exact List.drop_left' List.length_replicate

theorem peakWord_eq_rotate {r : ℕ} (b : Runs r) (i : Fin r) :
    peakWord b i = (valleyWord b i).rotate (b.a i) := by
  have hlen : b.a i ≤ (valleyWord b i).length := by
    rw [valleyWord_literal]
    simp only [List.length_append, List.length_replicate]
    omega
  unfold peakWord
  rw [List.rotate_eq_drop_append_take hlen]

theorem peakWord_literal {r : ℕ} (b : Runs r) (i : Fin r) :
    peakWord b i =
      List.replicate (b.c i) Gap.two ++ peakTail b i := by
  simp only [peakWord, valleyWord_drop, valleyWord_take,
    valleyTail, peakTail, List.append_assoc]

theorem peakWord_take {r : ℕ} (b : Runs r) (i : Fin r) :
    (peakWord b i).take (b.c i) =
      List.replicate (b.c i) Gap.two := by
  rw [peakWord_literal]
  exact List.take_left' List.length_replicate

theorem peakWord_drop {r : ℕ} (b : Runs r) (i : Fin r) :
    (peakWord b i).drop (b.c i) = peakTail b i := by
  rw [peakWord_literal]
  exact List.drop_left' List.length_replicate

theorem runArcWord_head_pos {r : ℕ} (b : Runs r)
    (k : ℕ) (i : Fin r) (hk : 0 < k) :
    (runArcWord b k i).head? = some Gap.one := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [runArcWord, runBlockAt, runBlock, List.head?_append,
      List.head?_replicate, if_neg (Nat.ne_of_gt (b.a_pos i))] <;> rfl

theorem valleyTail_head {r : ℕ} (b : Runs r) (i : Fin r) :
    (valleyTail b i).head? = some Gap.two := by
  simp only [valleyTail, List.head?_append, List.head?_replicate,
    if_neg (Nat.ne_of_gt (b.c_pos i))] <;> rfl

theorem peakTail_head {r : ℕ} (b : Runs r) (i : Fin r) :
    (peakTail b i).head? = some Gap.one := by
  by_cases hk : r-1 = 0
  · simp only [peakTail, hk, runArcWord, List.nil_append,
      List.head?_replicate, if_neg (Nat.ne_of_gt (b.a_pos i))]
  · have hkpos : 0 < r-1 := Nat.pos_of_ne_zero hk
    have hh := runArcWord_head_pos b (r-1) (next i) hkpos
    simp only [peakTail, List.head?_append, hh] <;> rfl

theorem valleyWord_cyclicRep {r : ℕ} (b : Runs r) (i : Fin r) :
    CyclicRep b.word (valleyWord b i) := by
  have hi : i.val ≤ (runBlocks b).length := by
    rw [runBlocks_length]
    exact i.isLt.le
  refine ⟨((runBlocks b).take i.val).flatten,
    ((runBlocks b).drop i.val).flatten, ?_, ?_⟩
  · rw [← runBlocks_flatten b, ← List.flatten_append,
      List.take_append_drop]
  · unfold valleyWord
    rw [List.rotate_eq_drop_append_take hi, List.flatten_append]

theorem valley_peak_cyclicRep {r : ℕ} (b : Runs r) (i : Fin r) :
    CyclicRep (valleyWord b i) (peakWord b i) :=
  ⟨(valleyWord b i).take (b.a i),
    (valleyWord b i).drop (b.a i),
    (List.take_append_drop _ _).symm, rfl⟩

theorem valleyWord_binaryClock {r : ℕ} (b : Runs r) (i : Fin r) :
    binaryClock (valleyWord b i) = binaryClock b.word :=
  (rotate_preserves_binary (valleyWord_cyclicRep b i)).symm

theorem valleyWord_oddClock {r : ℕ} (b : Runs r) (i : Fin r) :
    oddClock (valleyWord b i) = oddClock b.word :=
  (rotate_preserves_odd (valleyWord_cyclicRep b i)).symm

theorem peakWord_binaryClock {r : ℕ} (b : Runs r) (i : Fin r) :
    binaryClock (peakWord b i) = binaryClock b.word :=
  (rotate_preserves_binary (valley_peak_cyclicRep b i)).symm.trans
    (valleyWord_binaryClock b i)

theorem peakWord_oddClock {r : ℕ} (b : Runs r) (i : Fin r) :
    oddClock (peakWord b i) = oddClock b.word :=
  (rotate_preserves_odd (valley_peak_cyclicRep b i)).symm.trans
    (valleyWord_oddClock b i)

theorem valleyWord_closingDivisor {r : ℕ} (b : Runs r) (i : Fin r) :
    closingDivisor (valleyWord b i) = closingDivisor b.word := by
  simp only [closingDivisor_eq, valleyWord_binaryClock, valleyWord_oddClock]

theorem peakWord_closingDivisor {r : ℕ} (b : Runs r) (i : Fin r) :
    closingDivisor (peakWord b i) = closingDivisor b.word := by
  simp only [closingDivisor_eq, peakWord_binaryClock, peakWord_oddClock]

theorem clock_fin_flatMap (C : List Gap → ℕ)
    (h0 : C [] = 0)
    (hadd : ∀ u v : List Gap, C (u ++ v) = C u + C v)
    (n : ℕ) (f : Fin n → List Gap) :
    C ((List.finRange n).flatMap f) =
      ∑ i : Fin n, C (f i) := by
  induction n with
  | zero =>
    simp only [List.finRange_zero, List.flatMap_nil, h0,
      Fin.sum_univ_zero]
  | succ n ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map,
      hadd, Fin.sum_univ_succ, ih]

theorem run_binaryClock {r : ℕ} (b : Runs r) :
    binaryClock b.word = ∑ i : Fin r, (11 * b.a i + 16 * b.c i) := by
  calc
    binaryClock b.word =
        ∑ i : Fin r, binaryClock (runBlock (b.a i) (b.c i)) :=
      clock_fin_flatMap binaryClock rfl binaryClock_run_append r _
    _ = ∑ i : Fin r, (11 * b.a i + 16 * b.c i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [runBlock, binaryClock_run_append,
        binaryClock_run_replicate, binaryLength]

theorem run_oddClock {r : ℕ} (b : Runs r) :
    oddClock b.word = ∑ i : Fin r, (7 * b.a i + 10 * b.c i) := by
  calc
    oddClock b.word =
        ∑ i : Fin r, oddClock (runBlock (b.a i) (b.c i)) :=
      clock_fin_flatMap oddClock rfl oddClock_run_append r _
    _ = ∑ i : Fin r, (7 * b.a i + 10 * b.c i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [runBlock, oddClock_run_append,
        oddClock_run_replicate, oddLength]

theorem run_clock_balance {r : ℕ} (b : Runs r) :
    11 * oddClock b.word + 2 * (∑ i : Fin r, b.c i) =
      7 * binaryClock b.word := by
  simp only [run_oddClock, run_binaryClock, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  omega

theorem runs_word_ne_nil {r : ℕ} (hr : 0 < r) (b : Runs r) :
    b.word ≠ [] := by
  intro h
  change (List.finRange r).flatMap
    (fun i => runBlock (b.a i) (b.c i)) = [] at h
  let i : Fin r := ⟨0, hr⟩
  have he := List.flatMap_eq_nil_iff.mp h i (List.mem_finRange i)
  have hl := congrArg List.length he
  simp only [runBlock, List.length_append, List.length_replicate,
    List.length_nil] at hl
  have ha := b.a_pos i
  omega

theorem run_clocks {r : ℕ} (hr : 0 < r) (b : Runs r) :
    binaryClock b.word = (∑ i : Fin r, (11 * b.a i + 16 * b.c i)) ∧
    oddClock b.word = (∑ i : Fin r, (7 * b.a i + 10 * b.c i)) ∧
    0 < binaryClock b.word ∧ 0 < oddClock b.word ∧
    11 * oddClock b.word + 2 * (∑ i : Fin r, b.c i) =
      7 * binaryClock b.word := by
  have hn := runs_word_ne_nil hr b
  exact ⟨run_binaryClock b, run_oddClock b, binaryClock_pos hn,
    oddClock_pos hn, run_clock_balance b⟩

theorem run_clock_le {r : ℕ} (b : Runs r) :
    11 * oddClock b.word ≤ 7 * binaryClock b.word := by
  have he := run_clock_balance b
  omega

theorem run_closing_formula {r : ℕ} (b : Runs r) :
    closingDivisor b.word =
      (2 : ℤ) ^ (∑ i : Fin r, (11 * b.a i + 16 * b.c i)) -
      (3 : ℤ) ^ (∑ i : Fin r, (7 * b.a i + 10 * b.c i)) := by
  rw [closingDivisor_eq, run_binaryClock, run_oddClock]

theorem run_closing_coprime {r : ℕ} (hr : 0 < r) (b : Runs r) :
    IsCoprime (closingDivisor b.word) 2 ∧
    IsCoprime (closingDivisor b.word) 3 ∧
    IsCoprime (closingDivisor b.word) (55296 : ℤ) := by
  have hn := runs_word_ne_nil hr b
  obtain ⟨h2, h3⟩ := closingDivisor_clock_coprime hn
  have hc : IsCoprime (closingDivisor b.word) (55296 : ℤ) := by
    simpa only [pow_zero, mul_one] using centered_power_coprime hn 0
  exact ⟨h2, h3, hc⟩

theorem run_closing_pos_of_cycle {r : ℕ} (b : Runs r)
    (h : NativeCycle b.word) : 0 < closingDivisor b.word :=
  native_cycle_positive_closing h

theorem CycleCuts.arcPath {r : ℕ} {b : Runs r} (z : CycleCuts b)
    (k : ℕ) (i : Fin r) :
    NativePath (runArcWord b k i)
      (z.valley i) (z.valley (runIndex i k)) := by
  induction k generalizing i with
  | zero =>
    simpa only [runArcWord, runIndex_zero] using
      (NativePath.nil (z.valley i))
  | succ k ih =>
    have hfirst : NativePath (runBlockAt b i)
        (z.valley i) (z.valley (next i)) :=
      (z.up i).append (z.down i)
    simpa only [runArcWord, runIndex_next] using
      (hfirst.append (ih (next i)))

theorem CycleCuts.valleyPath {r : ℕ} {b : Runs r} (z : CycleCuts b)
    (i : Fin r) :
    NativePath (valleyWord b i) (z.valley i) (z.valley i) := by
  rw [valleyWord_eq_arc]
  simpa only [runIndex_period] using z.arcPath r i

theorem runIndex_after_tail {r : ℕ} (i : Fin r) :
    runIndex (next i) (r-1) = i := by
  have he : r-1+1 = r := by
    have hi := i.isLt
    omega
  rw [runIndex_next, he, runIndex_period]

theorem CycleCuts.valleyTailPath {r : ℕ} {b : Runs r} (z : CycleCuts b)
    (i : Fin r) :
    NativePath (valleyTail b i) (z.peak i) (z.valley i) := by
  have ht := z.arcPath (r-1) (next i)
  rw [runIndex_after_tail] at ht
  exact (z.down i).append ht

theorem CycleCuts.peakPath {r : ℕ} {b : Runs r} (z : CycleCuts b)
    (i : Fin r) :
    NativePath (peakWord b i) (z.peak i) (z.peak i) := by
  unfold peakWord
  rw [valleyWord_drop, valleyWord_take]
  exact (z.valleyTailPath i).append (z.up i)

theorem replicate_run_ne_nil (g : Gap) {n : ℕ} (hn : 0 < n) :
    List.replicate n g ≠ [] := by
  intro h
  have hl := congrArg List.length h
  simp only [List.length_replicate, List.length_nil] at hl
  omega

theorem CycleCuts.valley_native {r : ℕ} {b : Runs r} (z : CycleCuts b)
    (i : Fin r) : NativeSection (z.valley i) :=
  (z.up i).source (replicate_run_ne_nil Gap.one (b.a_pos i))

theorem CycleCuts.peak_native {r : ℕ} {b : Runs r} (z : CycleCuts b)
    (i : Fin r) : NativeSection (z.peak i) :=
  (z.down i).source (replicate_run_ne_nil Gap.two (b.c_pos i))

theorem valleyWord_ne_nil {r : ℕ} (b : Runs r) (i : Fin r) :
    valleyWord b i ≠ [] := by
  intro h
  rw [valleyWord_literal] at h
  exact replicate_run_ne_nil Gap.one (b.a_pos i)
    (List.append_eq_nil_iff.mp h).1

theorem peakWord_ne_nil {r : ℕ} (b : Runs r) (i : Fin r) :
    peakWord b i ≠ [] := by
  intro h
  rw [peakWord_literal] at h
  exact replicate_run_ne_nil Gap.two (b.c_pos i)
    (List.append_eq_nil_iff.mp h).1

theorem CycleCuts.valleyCycle {r : ℕ} {b : Runs r} (z : CycleCuts b)
    (i : Fin r) : NativeCycle (valleyWord b i) :=
  ⟨valleyWord_ne_nil b i, z.valley i, z.valleyPath i⟩

theorem CycleCuts.peakCycle {r : ℕ} {b : Runs r} (z : CycleCuts b)
    (i : Fin r) : NativeCycle (peakWord b i) :=
  ⟨peakWord_ne_nil b i, z.peak i, z.peakPath i⟩

theorem nativePath_fixed_num {w : List Gap} {x : ℤ}
    (h : NativePath w x x) :
    closingDivisor w * x = (wordAffine nativeAffine w).shift := by
  have he := trajectory_affine h.toTrajectory
  unfold closingDivisor
  rw [sub_mul]
  linear_combination he

theorem CycleCuts.valley_fixed {r : ℕ} {b : Runs r} (z : CycleCuts b)
    (i : Fin r) :
    closingDivisor b.word * z.valley i =
      (wordAffine nativeAffine (valleyWord b i)).shift := by
  have h := nativePath_fixed_num (z.valleyPath i)
  rw [valleyWord_closingDivisor] at h
  exact h

theorem CycleCuts.peak_fixed {r : ℕ} {b : Runs r} (z : CycleCuts b)
    (i : Fin r) :
    closingDivisor b.word * z.peak i =
      (wordAffine nativeAffine (peakWord b i)).shift := by
  have h := nativePath_fixed_num (z.peakPath i)
  rw [peakWord_closingDivisor] at h
  exact h

theorem runArcWord_add {r : ℕ} (b : Runs r)
    (m n : ℕ) (i : Fin r) :
    runArcWord b (m+n) i =
      runArcWord b m i ++ runArcWord b n (runIndex i m) := by
  induction m generalizing i with
  | zero =>
    simp only [Nat.zero_add, runArcWord, runIndex_zero, List.nil_append]
  | succ m ih =>
    have he : m+1+n = (m+n)+1 := by omega
    calc
      runArcWord b (m+1+n) i = runArcWord b ((m+n)+1) i :=
        congrArg (fun k => runArcWord b k i) he
      _ = runBlockAt b i ++ runArcWord b (m+n) (next i) := rfl
      _ = runBlockAt b i ++
          (runArcWord b m (next i) ++
            runArcWord b n (runIndex (next i) m)) :=
        congrArg (fun l : List Gap => runBlockAt b i ++ l) (ih (next i))
      _ = runArcWord b (m+1) i ++ runArcWord b n (runIndex i (m+1)) := by
        simp only [runArcWord, runIndex_next, List.append_assoc]

theorem runIndex_from_zero {r : ℕ} (hr : 0 < r) (i : Fin r) :
    runIndex (⟨0, hr⟩ : Fin r) i.val = i := by
  apply Fin.ext
  change (0+i.val) % r = i.val
  rw [Nat.zero_add, Nat.mod_eq_of_lt i.isLt]

theorem runIndex_to_zero {r : ℕ} (hr : 0 < r) (i : Fin r) :
    runIndex i (r-i.val) = (⟨0, hr⟩ : Fin r) := by
  apply Fin.ext
  change (i.val + (r-i.val)) % r = 0
  have he : i.val + (r-i.val) = r := by
    have hi := i.isLt
    omega
  rw [he, Nat.mod_self]

theorem nativePath_endpoint_eq {w : List Gap} {x y z : ℤ}
    (hy : NativePath w x y) (hz : NativePath w x z) : y = z := by
  have hd : (wordAffine nativeAffine w).denominator ≠ 0 := by
    rw [word_denominator nativeAffine
      (by intro g; cases g <;> norm_num [nativeAffine, den, binaryLength]) w]
    positivity
  exact mul_left_cancel₀ hd
    ((trajectory_affine hy.toTrajectory).trans
      (trajectory_affine hz.toTrajectory).symm)

theorem CycleCuts.marked_valley_split {r : ℕ} {b : Runs r}
    (z : CycleCuts b) (hr : 0 < r) {x : ℤ}
    (hmark : z.valley ⟨0, hr⟩ = x)
    (hx : NativePath b.word x x) (i : Fin r) :
    ∃ l t : List Gap, b.word = l ++ t ∧
      valleyWord b i = t ++ l ∧
      NativePath l x (z.valley i) ∧
      NativePath t (z.valley i) x := by
  let i0 : Fin r := ⟨0, hr⟩
  let l := runArcWord b i.val i0
  let t := runArcWord b (r-i.val) i
  have hmark' : z.valley i0 = x := hmark
  have hidx : runIndex i0 i.val = i := runIndex_from_zero hr i
  have hback : runIndex i (r-i.val) = i0 := runIndex_to_zero hr i
  have hn : i.val + (r-i.val) = r := by
    have hi := i.isLt
    omega
  have hn' : (r-i.val) + i.val = r := by omega
  have hword : b.word = l ++ t := by
    calc
      b.word = valleyWord b i0 :=
        (valleyWord_eq_word_at_zero b i0 rfl).symm
      _ = runArcWord b r i0 := valleyWord_eq_arc b i0
      _ = runArcWord b (i.val+(r-i.val)) i0 :=
        congrArg (fun k => runArcWord b k i0) hn.symm
      _ = l ++ t := by
        rw [runArcWord_add, hidx] <;> rfl
  have hrot : valleyWord b i = t ++ l := by
    calc
      valleyWord b i = runArcWord b r i := valleyWord_eq_arc b i
      _ = runArcWord b ((r-i.val)+i.val) i :=
        congrArg (fun k => runArcWord b k i) hn'.symm
      _ = t ++ l := by
        rw [runArcWord_add, hback] <;> rfl
  have hpre : NativePath l x (z.valley i) := by
    have hh := z.arcPath i.val i0
    rw [hmark', hidx] at hh
    exact hh
  have hwhole : NativePath (l ++ t) x x := by
    rw [← hword]
    exact hx
  obtain ⟨y, hl, ht⟩ := NativePath.split hwhole
  have hy : y = z.valley i := nativePath_endpoint_eq hl hpre
  subst y
  exact ⟨l, t, hword, hrot, hl, ht⟩

theorem CycleCuts.marked_peak_split {r : ℕ} {b : Runs r}
    (z : CycleCuts b) (i : Fin r)
    (h : NativePath (valleyWord b i) (z.valley i) (z.valley i)) :
    NativePath (List.replicate (b.a i) Gap.one)
      (z.valley i) (z.peak i) ∧
    NativePath (valleyTail b i) (z.peak i) (z.valley i) := by
  rw [valleyWord_literal] at h
  obtain ⟨y, hu, ht⟩ := NativePath.split h
  have he : y = z.peak i := nativePath_endpoint_eq hu (z.up i)
  subst y
  exact ⟨hu, ht⟩

theorem CycleCuts.rotatedPaths_on_mark {r : ℕ} {b : Runs r}
    (z : CycleCuts b) (hr : 0 < r) {x : ℤ}
    (hmark : z.valley ⟨0, hr⟩ = x)
    (hx : NativePath b.word x x) (i : Fin r) :
    NativePath (valleyWord b i) (z.valley i) (z.valley i) ∧
    NativePath (peakWord b i) (z.peak i) (z.peak i) := by
  obtain ⟨l, t, _, hrot, hl, ht⟩ :=
    z.marked_valley_split hr hmark hx i
  have hv : NativePath (valleyWord b i) (z.valley i) (z.valley i) := by
    rw [hrot]
    exact ht.append hl
  obtain ⟨hu, htail⟩ := z.marked_peak_split i hv
  refine ⟨hv, ?_⟩
  unfold peakWord
  rw [valleyWord_drop, valleyWord_take]
  exact htail.append hu

end CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.valleyWord_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.valleyWord_order

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.peakWord_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.peakWord_literal

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.run_clocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.run_clocks

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.run_closing_coprime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.run_closing_coprime

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.CycleCuts.rotatedPaths_on_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.CycleCuts.rotatedPaths_on_mark


