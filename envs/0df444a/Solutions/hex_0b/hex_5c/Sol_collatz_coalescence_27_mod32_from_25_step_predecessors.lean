-- Prove2me | solution 1 for collatz_coalescence_27_mod32_from_25_step_predecessors
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T19:40:00.448228+00:00
-- url     : https://prove2.me/submissions/9899ac14-348d-4f2d-8613-0062e98bdcc6

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

set_option autoImplicit false

private theorem stepEven (n : ℕ) (h : n % 2 = 0) : collatzStep n = n / 2 := by
  rw [collatzStep, if_pos (Nat.even_iff.mpr h)]

private theorem stepOdd (n : ℕ) (h : n % 2 = 1) : collatzStep n = 3*n+1 := by
  rw [collatzStep, if_neg (by rw [Nat.even_iff, h]; decide)]

private def shortcut (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3*x+1) / 2

private def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, r => (if r % 2 = 0 then 0 else 1) + oddCount k (shortcut r)

private theorem shortcutAdd (r q : ℕ) :
    shortcut (r + 2*q) = shortcut r + (if r % 2 = 0 then 1 else 3)*q := by
  by_cases h : r % 2 = 0
  · have h' : (r+2*q) % 2 = 0 := by omega
    simp only [shortcut, if_pos h, if_pos h', one_mul]
    omega
  · have h' : (r+2*q) % 2 ≠ 0 := by omega
    simp only [shortcut, if_neg h, if_neg h']
    omega

private theorem shortcutProgression (k r q : ℕ) :
    shortcut^[k] (r + 2^k*q) = shortcut^[k] r + 3^(oddCount k r)*q := by
  induction k generalizing r q with
  | zero => simp [oddCount]
  | succ k ih =>
    let a := if r%2=0 then 1 else 3
    have hh : 2^(k+1)*q=2*(2^k*q) := by rw [pow_succ]; ring
    rw [Function.iterate_succ_apply, hh, shortcutAdd, Function.iterate_succ_apply]
    change shortcut^[k] (shortcut r + a*(2^k*q)) =
      shortcut^[k] (shortcut r) + 3^(oddCount (k+1) r)*q
    rw [show a*(2^k*q)=2^k*(a*q) by ring, ih, oddCount, pow_add]
    by_cases h : r%2=0
    · simp [a,h]
    · simp [a,h]
      ring

private theorem shortcutCountProgression (t x q : ℕ) :
    oddCount t (x + 2 ^ t * q) = oddCount t x := by
  induction t generalizing x q with
  | zero => simp [oddCount]
  | succ t ih =>
    let a := if x % 2 = 0 then 1 else 3
    have hmul : 2 ^ (t + 1) * q = 2 * (2 ^ t * q) := by rw [pow_succ]; ring
    have hp : (x + 2 * (2 ^ t * q)) % 2 = x % 2 := by omega
    rw [hmul, oddCount, oddCount, hp, shortcutAdd]
    change (if x % 2 = 0 then 0 else 1) + oddCount t (shortcut x + a * (2 ^ t * q)) =
      (if x % 2 = 0 then 0 else 1) + oddCount t (shortcut x)
    rw [show a * (2 ^ t * q) = 2 ^ t * (a * q) by ring, ih]

private theorem ordinaryShortcutStep (x : ℕ) :
    collatzStep^[(if x % 2 = 0 then 1 else 2)] x = shortcut x := by
  by_cases he : x % 2 = 0
  · rw [if_pos he, Function.iterate_one, stepEven x he, shortcut, if_pos he]
  · rw [if_neg he]
    change collatzStep (collatzStep x) = shortcut x
    rw [stepOdd x (by omega), stepEven (3 * x + 1) (by omega), shortcut, if_neg he]

private theorem ordinaryShortcutCount (t x : ℕ) :
    collatzStep^[t + oddCount t x] x = shortcut^[t] x := by
  induction t generalizing x with
  | zero => simp [oddCount]
  | succ t ih =>
    have hsum : (t + 1) + oddCount (t + 1) x =
        (t + oddCount t (shortcut x)) + (if x % 2 = 0 then 1 else 2) := by
      rw [oddCount]
      split <;> omega
    rw [hsum, Function.iterate_add_apply, ordinaryShortcutStep, ih, Function.iterate_succ_apply]

private abbrev Row := ℕ × ℕ × ℕ

private def ValidRow (t o m : ℕ) (row : Row) : Prop :=
  let r := row.1
  let n₀ := row.2.1
  let k₀ := row.2.2
  n₀ % 32 = 27 ∧ n₀ % m = r ∧ n₀ < 32 * m ∧
    0 < k₀ ∧ k₀ < n₀ ∧ oddCount t n₀ = o ∧ oddCount 15 k₀ = 10 ∧
    shortcut^[t] n₀ = shortcut^[15] k₀

private instance (t o m : ℕ) (row : Row) : Decidable (ValidRow t o m row) := by
  unfold ValidRow
  infer_instance

private theorem emitFromRow (n t o m nBlock kBlock : ℕ) (row : Row)
    (hlarge : 1358954496 ≤ n) (hclass : n % 32 = 27) (hr : n % m = row.1)
    (hcap : 32 * m ≤ 1358954496) (hcoprime : Nat.Coprime 32 m)
    (hnBlock : 2 ^ t * nBlock = 32 * m)
    (hkBlock : 2 ^ 15 * kBlock ≤ 32 * m)
    (hScale : 3 ^ o * nBlock = 3 ^ 10 * kBlock)
    (hrow : ValidRow t o m row) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ collatzStep^[t + o] n = collatzStep^[25] k := by
  let n₀ := row.2.1
  let k₀ := row.2.2
  obtain ⟨hn32, hnm, hnbase, hkpositive, hklt, hCountN, hCountK, hMeet⟩ := hrow
  have hmod32 : Nat.ModEq 32 n₀ n := hn32.trans hclass.symm
  have hmodm : Nat.ModEq m n₀ n := hnm.trans hr.symm
  have hmod : Nat.ModEq (32 * m) n₀ n :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcoprime).mp ⟨hmod32, hmodm⟩
  have hnle : n₀ ≤ n := hnbase.le.trans (hcap.trans hlarge)
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hnle).mp hmod
  have hnparam : n = n₀ + 2 ^ t * (nBlock * q) := by
    rw [← mul_assoc, hnBlock]
    omega
  let k := k₀ + 2 ^ 15 * (kBlock * q)
  have hkparam : k < n := by
    change k₀ + 2 ^ 15 * (kBlock * q) < n
    calc
      _ = k₀ + (2 ^ 15 * kBlock) * q := by rw [mul_assoc]
      _ < n₀ + (32 * m) * q :=
        Nat.add_lt_add_of_lt_of_le hklt (Nat.mul_le_mul_right q hkBlock)
      _ = n := by rw [hnparam, ← mul_assoc, hnBlock]
  have hCountN' : oddCount t n = o := by rw [hnparam, shortcutCountProgression, hCountN]
  have hCountK' : oddCount 15 k = 10 := by rw [shortcutCountProgression, hCountK]
  have hEqual : shortcut^[t] n = shortcut^[15] k := by
    change shortcut^[t] n = shortcut^[15] (k₀ + 2 ^ 15 * (kBlock * q))
    rw [hnparam, shortcutProgression, shortcutProgression, hMeet, hCountN, hCountK,
      ← mul_assoc, hScale, mul_assoc]
  refine ⟨k, hkpositive.trans_le (Nat.le_add_right _ _), hkparam, ?_⟩
  rwa [← hCountN', ordinaryShortcutCount, show (25 : ℕ) = 15 + 10 by decide,
    ← hCountK', ordinaryShortcutCount]

private def rowsSeven : List Row := [(51, 52539, 49199), (645, 5019, 4699), (666, 7227, 6767), (726, 33531, 31399), (816, 3003, 2811), (897, 31515, 29511), (1260, 29691, 27803), (1341, 58203, 54503), (1674, 43227, 40479)]
private def rowsTwo : List Row := [(673, 591163, 492079), (894, 611067, 508647), (2595, 160059, 133231), (3306, 534747, 445119), (3729, 279291, 232479), (6276, 577083, 480359), (7045, 361339, 300775), (7977, 126075, 104943), (8746, 540187, 449647), (9111, 245307, 204191), (9457, 285019, 237247), (9880, 29563, 24607), (10236, 423579, 352583), (12427, 327355, 272487), (12504, 32187, 26791), (13455, 92187, 76735), (14128, 506203, 421359), (14205, 211035, 175663), (15262, 625435, 520607), (16146, 75195, 62591), (16387, 173851, 144711), (16425, 134523, 111975), (18126, 313371, 260847), (18655, 412315, 343207), (19260, 432603, 360095)]

private theorem residuesSeven : rowsSeven.map Prod.fst = [51, 645, 666, 726, 816, 897, 1260, 1341, 1674] := rfl
private theorem residuesTwo : rowsTwo.map Prod.fst = [673, 894, 2595, 3306, 3729, 6276, 7045, 7977, 8746, 9111, 9457, 9880, 10236, 12427, 12504, 13455, 14128, 14205, 15262, 16146, 16387, 16425, 18126, 18655, 19260] := rfl

private theorem rowsSevenCertified : ∀ row ∈ rowsSeven, ValidRow 4 3 2187 row := by decide
private theorem rowsTwoCertified : ∀ row ∈ rowsTwo, ValidRow 1 1 19683 row := by decide

theorem solution (n : ℕ)
    (hlarge : 1358954496 ≤ n) (hclass : n % 32 = 27)
    (hr : n % 2187 ∈ ([51, 645, 666, 726, 816, 897, 1260, 1341, 1674] : List ℕ) ∨
          n % 19683 ∈ ([673, 894, 2595, 3306, 3729, 6276, 7045, 7977, 8746, 9111, 9457, 9880, 10236, 12427, 12504, 13455, 14128, 14205, 15262, 16146, 16387, 16425, 18126, 18655, 19260] : List ℕ)) :
    ∃ k a : ℕ, 0 < k ∧ k < n ∧ (a = 2 ∨ a = 7) ∧
      collatzStep^[a] n = collatzStep^[25] k := by
  rcases hr with hseven | htwo
  · rw [← residuesSeven] at hseven
    obtain ⟨row, hrow, hres⟩ := List.mem_map.mp hseven
    obtain ⟨k, hkpos, hklt, hmeet⟩ :=
      emitFromRow n 4 3 2187 4374 2 row hlarge hclass hres.symm
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (rowsSevenCertified row hrow)
    exact ⟨k, 7, hkpos, hklt, Or.inr rfl, hmeet⟩
  · rw [← residuesTwo] at htwo
    obtain ⟨row, hrow, hres⟩ := List.mem_map.mp htwo
    obtain ⟨k, hkpos, hklt, hmeet⟩ :=
      emitFromRow n 1 1 19683 314928 16 row hlarge hclass hres.symm
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (rowsTwoCertified row hrow)
    exact ⟨k, 2, hkpos, hklt, Or.inl rfl, hmeet⟩
