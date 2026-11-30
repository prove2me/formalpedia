-- Prove2me | solution 1 for LefebvreVariations.markov_unicity_le_300
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T23:13:22.73713+00:00
-- url     : https://prove2.me/submissions/c179904c-27ae-4172-b8c8-13d06209e759

import Mathlib

lemma descent (m : ℕ) (hm : 1 ≤ m) : ∀ s x y, x + y ≤ s → x ^ 2 + y ^ 2 + m ^ 2 = 3 * x * y * m →
    ∃ p1 p2 : ℕ, 0 < p1 ∧ 0 < p2 ∧ p1 ≤ p2 ∧ p2 ≤ m ∧ p1 ^ 2 + p2 ^ 2 + m ^ 2 = 3 * p1 * p2 * m := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro x y hs h
  -- WLOG x ≤ y
  wlog hxy : x ≤ y generalizing x y
  · exact this y x (by omega) (by linarith [h]) (by omega)
  have hx : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · subst h0; simp at h; nlinarith
    · exact h0
  have hy : 0 < y := by omega
  by_cases hym : y ≤ m
  · exact ⟨x, y, hx, hy, hxy, hym, h⟩
  push_neg at hym
  -- Vieta jump: y' = 3xm - y
  have hz : (y : ℤ) * (3 * x * m - y) = x ^ 2 + m ^ 2 := by
    have : ((x : ℤ) ^ 2 + y ^ 2 + m ^ 2) = 3 * x * y * m := by exact_mod_cast h
    linarith
  have hpos : (0 : ℤ) < 3 * x * m - y := by
    have : (0 : ℤ) < x ^ 2 + m ^ 2 := by positivity
    rw [← hz] at this
    exact pos_of_mul_pos_right this (by positivity)
  -- the other root is smaller than y
  have hlt : (3 * x * m - y : ℤ) < y := by
    by_contra hge
    push_neg at hge
    -- then y ≤ 3xm/2, and f(M) ≤ 0 argument
    rcases le_total x m with hxm | hxm
    · -- M = m, μ = x
      have h1 : (y : ℤ) * y ≤ y * (3 * x * m - y) := by nlinarith
      rw [hz] at h1
      have : (m : ℤ) < y := by exact_mod_cast hym
      have hx1 : (1 : ℤ) ≤ x := by exact_mod_cast hx
      have hxm' : (x : ℤ) ≤ m := by exact_mod_cast hxm
      nlinarith
    · have h1 : (y : ℤ) * y ≤ y * (3 * x * m - y) := by nlinarith
      rw [hz] at h1
      have hxy' : (x : ℤ) ≤ y := by exact_mod_cast hxy
      have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
      have hmx : (m : ℤ) ≤ x := by exact_mod_cast hxm
      have hmy : (m : ℤ) < y := by exact_mod_cast hym
      nlinarith
  obtain ⟨y', hy'⟩ : ∃ y' : ℕ, (y' : ℤ) = 3 * x * m - y := ⟨(3 * x * m - y : ℤ).toNat, by omega⟩
  have hy'lt : y' < y := by have : (y' : ℤ) < y := by rw [hy']; exact hlt
                            exact_mod_cast this
  have heq : x ^ 2 + y' ^ 2 + m ^ 2 = 3 * x * y' * m := by
    have h' : ((x : ℤ) ^ 2 + y ^ 2 + m ^ 2) = 3 * x * y * m := by exact_mod_cast h
    have : ((x : ℤ) ^ 2 + (y' : ℤ) ^ 2 + m ^ 2) = 3 * x * y' * m := by rw [hy']; nlinarith
    exact_mod_cast this
  exact ih (x + y') (by omega) x y' le_rfl heq

def eqB (p1 p2 m : ℕ) : Bool := p1 ^ 2 + p2 ^ 2 + m ^ 2 == 3 * p1 * p2 * m

def rootsOf (p1 m : ℕ) : List ℕ :=
  [(3 * p1 * m + Nat.sqrt (9 * p1 ^ 2 * m ^ 2 - 4 * (p1 ^ 2 + m ^ 2))) / 2,
   (3 * p1 * m - Nat.sqrt (9 * p1 ^ 2 * m ^ 2 - 4 * (p1 ^ 2 + m ^ 2))) / 2]

def solsM (m : ℕ) : List (ℕ × ℕ) :=
  (List.range' 1 17).flatMap fun p1 =>
    (((rootsOf p1 m).dedup).filter fun r => decide (p1 ≤ r) && decide (r ≤ m) && eqB p1 r m).map
      fun r => (p1, r)

lemma sols_check : (List.range' 1 300).all (fun m => decide ((solsM m).length ≤ 1)) = true := by
  decide +kernel

lemma mem_sols (m p1 p2 : ℕ) (hm300 : m ≤ 300) (h1 : 0 < p1) (h12 : p1 ≤ p2) (h2 : p2 ≤ m)
    (h : p1 ^ 2 + p2 ^ 2 + m ^ 2 = 3 * p1 * p2 * m) : (p1, p2) ∈ solsM m := by
  have hZ : ((2 * p2 : ℤ) - 3 * p1 * m) ^ 2 = 9 * p1 ^ 2 * m ^ 2 - 4 * (p1 ^ 2 + m ^ 2) := by
    have : ((p1 : ℤ) ^ 2 + p2 ^ 2 + m ^ 2) = 3 * p1 * p2 * m := by exact_mod_cast h
    nlinarith
  set t := ((2 * p2 : ℤ) - 3 * p1 * m).natAbs
  have hle : 4 * (p1 ^ 2 + m ^ 2) ≤ 9 * p1 ^ 2 * m ^ 2 := by
    have : (4 * ((p1 : ℤ) ^ 2 + m ^ 2)) ≤ 9 * p1 ^ 2 * m ^ 2 := by nlinarith [sq_nonneg ((2 * p2 : ℤ) - 3 * p1 * m)]
    exact_mod_cast this
  have hD : 9 * p1 ^ 2 * m ^ 2 - 4 * (p1 ^ 2 + m ^ 2) = t * t := by
    have : ((t * t : ℕ) : ℤ) = ((9 * p1 ^ 2 * m ^ 2 - 4 * (p1 ^ 2 + m ^ 2) : ℕ) : ℤ) := by
      push_cast [hle]
      rw [← hZ, Int.natAbs_mul_self' ]
      push_cast; ring
    exact_mod_cast this.symm
  have hroot : p2 ∈ rootsOf p1 m := by
    simp only [rootsOf, hD, Nat.sqrt_eq, List.mem_cons, List.not_mem_nil, or_false]
    have habs : (t : ℤ) = |(2 * p2 : ℤ) - 3 * p1 * m| := Int.natCast_natAbs _
    have hK : ((3 * p1 * m : ℕ) : ℤ) = 3 * p1 * m := by push_cast; ring
    generalize 3 * p1 * m = K at hK ⊢
    rcases le_total (K : ℤ) (2 * p2) with hc | hc
    · left
      rw [abs_of_nonneg (by linarith)] at habs
      have : 2 * p2 = K + t := by
        have : ((2 * p2 : ℕ) : ℤ) = ((K + t : ℕ) : ℤ) := by push_cast; linarith
        exact_mod_cast this
      omega
    · right
      rw [abs_of_nonpos (by linarith)] at habs
      have : 2 * p2 + t = K := by
        have : ((2 * p2 + t : ℕ) : ℤ) = (K : ℤ) := by push_cast; linarith
        exact_mod_cast this
      omega
  simp only [solsM, List.mem_flatMap, List.mem_range'_1, List.mem_map, List.mem_filter,
    List.mem_dedup, Bool.and_eq_true, decide_eq_true_eq]
  have hp1 : p1 * p1 ≤ 300 := by
    have hpp : p1 * p2 ≤ m := by
      by_contra hc; push_neg at hc
      have : 3 * p1 * p2 * m > 3 * m * m := by nlinarith
      nlinarith
    nlinarith
  have hp17 : p1 ≤ 17 := by nlinarith
  refine ⟨p1, ⟨h1, by omega⟩, p2, ⟨hroot, ⟨h12, h2⟩, ?_⟩, rfl⟩
  simp [eqB, h]

theorem solution : ∀ m : ℕ, 1 ≤ m → m ≤ 300 →
    (∃ x y : ℕ, x ^ 2 + y ^ 2 + m ^ 2 = 3 * x * y * m) →
    ∃! p : ℕ × ℕ, 0 < p.1 ∧ 0 < p.2 ∧ p.1 ≤ p.2 ∧ p.2 ≤ m ∧
      p.1 ^ 2 + p.2 ^ 2 + m ^ 2 = 3 * p.1 * p.2 * m := by
  intro m hm1 hm2 ⟨x, y, hxy⟩
  obtain ⟨p1, p2, h1, h2, h12, h2m, heq⟩ := descent m hm1 (x + y) x y le_rfl hxy
  refine ⟨(p1, p2), ⟨h1, h2, h12, h2m, heq⟩, ?_⟩
  rintro ⟨q1, q2⟩ ⟨g1, g2, g12, g2m, geq⟩
  have hl := List.all_eq_true.mp sols_check m (List.mem_range'_1.mpr ⟨hm1, by omega⟩)
  simp only [decide_eq_true_eq] at hl
  have ha := mem_sols m p1 p2 hm2 h1 h12 h2m heq
  have hb := mem_sols m q1 q2 hm2 g1 g12 g2m geq
  generalize solsM m = L at ha hb hl
  match L, hl with
  | [], _ => simp at ha
  | [a], _ => simp at ha hb; rw [ha, hb]
