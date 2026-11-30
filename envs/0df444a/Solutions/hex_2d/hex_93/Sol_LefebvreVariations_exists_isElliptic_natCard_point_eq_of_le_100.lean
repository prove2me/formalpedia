-- Prove2me | solution 1 for LefebvreVariations.exists_isElliptic_natCard_point_eq_of_le_100
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-29T08:46:16.595244+00:00
-- url     : https://prove2.me/submissions/b058886a-ff80-4e5e-b386-ba353824d4ea

import Mathlib

set_option autoImplicit false

open WeierstrassCurve

namespace HasseAux

/-- The points of an elliptic curve over a finite field: the point at infinity and the affine
solutions of the Weierstrass equation. -/
theorem card_point {F : Type} [Field F] [Fintype F] [DecidableEq F] (W : WeierstrassCurve F)
    [W.IsElliptic] :
    Nat.card W.toAffine.Point =
      1 + (Finset.univ.filter (fun q : F × F =>
        q.2 ^ 2 + W.a₁ * q.1 * q.2 + W.a₃ * q.2 =
          q.1 ^ 3 + W.a₂ * q.1 ^ 2 + W.a₄ * q.1 + W.a₆)).card := by
  classical
  let S := {q : F × F // q.2 ^ 2 + W.a₁ * q.1 * q.2 + W.a₃ * q.2 =
    q.1 ^ 3 + W.a₂ * q.1 ^ 2 + W.a₄ * q.1 + W.a₆}
  let e : W.toAffine.Point ≃ Option S :=
    { toFun := fun P => match P with
        | .zero => none
        | .some x y h => some ⟨(x, y), (Affine.equation_iff x y).1 h.1⟩
      invFun := fun o => match o with
        | none => .zero
        | some q => .some q.1.1 q.1.2
            (Affine.equation_iff_nonsingular.1
              ((Affine.equation_iff q.1.1 q.1.2).2 q.2))
      left_inv := by
        rintro (_ | ⟨x, y, h⟩) <;> rfl
      right_inv := by
        rintro (_ | ⟨⟨x, y⟩, h⟩) <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype,
    add_comm]

/-- The number of square roots of `c` in `ZMod p`, computed by Euler's criterion. -/
def sqc (p : ℕ) (c : ZMod p) : ℕ := if c = 0 then 1 else if c ^ (p / 2) = 1 then 2 else 0

theorem card_sqrt (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod p) :
    (Finset.univ.filter (fun y : ZMod p => y ^ 2 = c)).card = sqc p c := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 hd)
  unfold sqc
  split_ifs with h0 h1
  · subst h0
    rw [Finset.card_eq_one]
    exact ⟨0, by ext y; simp⟩
  · obtain ⟨r, hr⟩ := (ZMod.euler_criterion p h0).2 h1
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact h0 (by simpa using hr)
    have hne : r ≠ -r := by
      intro h
      have h3 : (2 : ZMod p) * r = 0 := by linear_combination h
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact h2 h4
      · exact hr0 h4
    have hset : Finset.univ.filter (fun y : ZMod p => y ^ 2 = c) = {r, -r} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [hr]
      constructor
      · intro h
        have h5 : (y - r) * (y + r) = 0 := by linear_combination h
        rcases mul_eq_zero.1 h5 with h6 | h6
        · exact Or.inl (by linear_combination h6)
        · exact Or.inr (by linear_combination h6)
      · rintro (rfl | rfl) <;> ring
    rw [hset, Finset.card_pair hne]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ hy
    exact h1 ((ZMod.euler_criterion p h0).1 ⟨y, by rw [← hy]; ring⟩)

/-- The count used for curves `y² = x³ + a₂x² + a₄x + a₆` over `ZMod p`, `p` odd. -/
def cnt (p : ℕ) [NeZero p] (a2 a4 a6 : ZMod p) : ℕ :=
  1 + ∑ x : ZMod p, sqc p (x ^ 3 + a2 * x ^ 2 + a4 * x + a6)

theorem card_point_short (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a2 a4 a6 : ZMod p)
    [(⟨0, a2, 0, a4, a6⟩ : WeierstrassCurve (ZMod p)).IsElliptic] :
    Nat.card (⟨0, a2, 0, a4, a6⟩ : WeierstrassCurve (ZMod p)).toAffine.Point = cnt p a2 a4 a6 := by
  rw [card_point, cnt]
  congr 1
  simp only [zero_mul, add_zero]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← card_sqrt p hp2, Finset.card_filter]


/-- Binary exponentiation, least significant bit first. -/
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * ofBits l

def bpow {M : Type} [Monoid M] (c : M) : List Bool → M
  | [] => 1
  | b :: l => (fun s => if b then s * s * c else s * s) (bpow c l)

theorem ofBits_false (l : List Bool) : ofBits (false :: l) = 2 * ofBits l := by
  simp [ofBits]

theorem ofBits_true (l : List Bool) : ofBits (true :: l) = 2 * ofBits l + 1 := by
  simp [ofBits]
  omega

theorem bpow_eq {M : Type} [Monoid M] (c : M) (l : List Bool) : bpow c l = c ^ ofBits l := by
  induction l with
  | nil => simp [bpow, ofBits]
  | cons b l ih =>
    cases b
    · have h : bpow c (false :: l) = bpow c l * bpow c l := rfl
      rw [h, ih, ofBits_false, two_mul, pow_add]
    · have h : bpow c (true :: l) = bpow c l * bpow c l * c := rfl
      rw [h, ih, ofBits_true, two_mul, pow_succ, pow_add]

/-- The same count as `sqc`, with the power computed by repeated squaring. -/
def sqb {p : ℕ} (bits : List Bool) (c : ZMod p) : ℕ :=
  if c = 0 then 1 else if bpow c bits = 1 then 2 else 0

def cntb (p : ℕ) [NeZero p] (bits : List Bool) (a2 a4 a6 : ZMod p) : ℕ :=
  1 + ∑ x : ZMod p, sqb bits (x ^ 3 + a2 * x ^ 2 + a4 * x + a6)

theorem cntb_eq (p : ℕ) [NeZero p] (bits : List Bool) (hb : ofBits bits = p / 2)
    (a2 a4 a6 : ZMod p) : cntb p bits a2 a4 a6 = cnt p a2 a4 a6 := by
  simp only [cntb, cnt, sqb, sqc, bpow_eq, hb]

theorem ex_short (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (bits : List Bool)
    (hb : ofBits bits = p / 2) (a2 a4 a6 : ZMod p) (N : ℕ)
    (hΔ : (⟨0, a2, 0, a4, a6⟩ : WeierstrassCurve (ZMod p)).Δ ≠ 0)
    (hc : cntb p bits a2 a4 a6 = N) :
    ∃ E : WeierstrassCurve (ZMod p), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  have hE : (⟨0, a2, 0, a4, a6⟩ : WeierstrassCurve (ZMod p)).IsElliptic :=
    ⟨isUnit_iff_ne_zero.2 hΔ⟩
  exact ⟨⟨0, a2, 0, a4, a6⟩, hE, by rw [card_point_short p hp2, ← cntb_eq p bits hb, hc]⟩

theorem ex_two (W : WeierstrassCurve (ZMod 2)) (N : ℕ) (hΔ : W.Δ ≠ 0)
    (hc : 1 + (Finset.univ.filter (fun q : ZMod 2 × ZMod 2 =>
        q.2 ^ 2 + W.a₁ * q.1 * q.2 + W.a₃ * q.2 =
          q.1 ^ 3 + W.a₂ * q.1 ^ 2 + W.a₄ * q.1 + W.a₆)).card = N) :
    ∃ E : WeierstrassCurve (ZMod 2), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  have hE : W.IsElliptic := ⟨isUnit_iff_ne_zero.2 hΔ⟩
  exact ⟨W, hE, by rw [card_point, hc]⟩

/-- The Hasse window as an inequality between integers. -/
theorem window (p N : ℕ) (hN : |(N : ℝ) - ((p : ℝ) + 1)| < 2 * Real.sqrt (p : ℝ)) :
    ((N : ℤ) - ((p : ℤ) + 1)) ^ 2 < 4 * (p : ℤ) := by
  have h1 : ((N : ℝ) - ((p : ℝ) + 1)) ^ 2 < (2 * Real.sqrt (p : ℝ)) ^ 2 := by
    rw [← sq_abs]
    exact pow_lt_pow_left₀ hN (abs_nonneg _) (by norm_num)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)] at h1
  have h2 : ((((N : ℤ) - ((p : ℤ) + 1)) ^ 2 : ℤ) : ℝ) < ((4 * (p : ℤ) : ℤ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h2

instance fact_5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance fact_7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance fact_11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
instance fact_13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance fact_17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩
instance fact_19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩
instance fact_23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩
instance fact_29 : Fact (Nat.Prime 29) := ⟨by norm_num⟩
instance fact_31 : Fact (Nat.Prime 31) := ⟨by norm_num⟩
instance fact_37 : Fact (Nat.Prime 37) := ⟨by norm_num⟩
instance fact_41 : Fact (Nat.Prime 41) := ⟨by norm_num⟩
instance fact_43 : Fact (Nat.Prime 43) := ⟨by norm_num⟩
instance fact_47 : Fact (Nat.Prime 47) := ⟨by norm_num⟩
instance fact_53 : Fact (Nat.Prime 53) := ⟨by norm_num⟩
instance fact_59 : Fact (Nat.Prime 59) := ⟨by norm_num⟩
instance fact_61 : Fact (Nat.Prime 61) := ⟨by norm_num⟩
instance fact_67 : Fact (Nat.Prime 67) := ⟨by norm_num⟩
instance fact_71 : Fact (Nat.Prime 71) := ⟨by norm_num⟩
instance fact_73 : Fact (Nat.Prime 73) := ⟨by norm_num⟩
instance fact_79 : Fact (Nat.Prime 79) := ⟨by norm_num⟩
instance fact_83 : Fact (Nat.Prime 83) := ⟨by norm_num⟩
instance fact_89 : Fact (Nat.Prime 89) := ⟨by norm_num⟩
instance fact_97 : Fact (Nat.Prime 97) := ⟨by norm_num⟩

theorem case_2 (N : ℕ) (h : ((N : ℤ) - (((2 : ℕ) : ℤ) + 1)) ^ 2 < 4 * ((2 : ℕ) : ℤ)) :
    ∃ E : WeierstrassCurve (ZMod 2), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  push_cast at h
  have hlo : (1 : ℤ) ≤ N := by nlinarith
  have hhi : (N : ℤ) ≤ 5 := by nlinarith
  have hlo' : 1 ≤ N := by omega
  have hhi' : N ≤ 5 := by omega
  clear h hlo hhi
  interval_cases N
  · exact ex_two ⟨0, 0, 1, 1, 1⟩ 1 (by decide +kernel) (by decide +kernel)
  · exact ex_two ⟨1, 0, 1, 0, 1⟩ 2 (by decide +kernel) (by decide +kernel)
  · exact ex_two ⟨0, 0, 1, 0, 0⟩ 3 (by decide +kernel) (by decide +kernel)
  · exact ex_two ⟨1, 0, 0, 0, 1⟩ 4 (by decide +kernel) (by decide +kernel)
  · exact ex_two ⟨0, 0, 1, 1, 0⟩ 5 (by decide +kernel) (by decide +kernel)

theorem case_3 (N : ℕ) (h : ((N : ℤ) - (((3 : ℕ) : ℤ) + 1)) ^ 2 < 4 * ((3 : ℕ) : ℤ)) :
    ∃ E : WeierstrassCurve (ZMod 3), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  push_cast at h
  have hlo : (1 : ℤ) ≤ N := by nlinarith
  have hhi : (N : ℤ) ≤ 7 := by nlinarith
  have hlo' : 1 ≤ N := by omega
  have hhi' : N ≤ 7 := by omega
  clear h hlo hhi
  interval_cases N
  · exact ex_short 3 (by norm_num) [true] (by decide) 0 2 2 1 (by decide +kernel) (by decide +kernel)
  · exact ex_short 3 (by norm_num) [true] (by decide) 2 0 2 2 (by decide +kernel) (by decide +kernel)
  · exact ex_short 3 (by norm_num) [true] (by decide) 1 0 2 3 (by decide +kernel) (by decide +kernel)
  · exact ex_short 3 (by norm_num) [true] (by decide) 0 1 0 4 (by decide +kernel) (by decide +kernel)
  · exact ex_short 3 (by norm_num) [true] (by decide) 2 0 1 5 (by decide +kernel) (by decide +kernel)
  · exact ex_short 3 (by norm_num) [true] (by decide) 1 0 1 6 (by decide +kernel) (by decide +kernel)
  · exact ex_short 3 (by norm_num) [true] (by decide) 0 2 1 7 (by decide +kernel) (by decide +kernel)

theorem case_5 (N : ℕ) (h : ((N : ℤ) - (((5 : ℕ) : ℤ) + 1)) ^ 2 < 4 * ((5 : ℕ) : ℤ)) :
    ∃ E : WeierstrassCurve (ZMod 5), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  push_cast at h
  have hlo : (2 : ℤ) ≤ N := by nlinarith
  have hhi : (N : ℤ) ≤ 10 := by nlinarith
  have hlo' : 2 ≤ N := by omega
  have hhi' : N ≤ 10 := by omega
  clear h hlo hhi
  interval_cases N
  · exact ex_short 5 (by norm_num) [false, true] (by decide) 0 2 0 2 (by decide +kernel) (by decide +kernel)
  · exact ex_short 5 (by norm_num) [false, true] (by decide) 0 4 2 3 (by decide +kernel) (by decide +kernel)
  · exact ex_short 5 (by norm_num) [false, true] (by decide) 0 1 0 4 (by decide +kernel) (by decide +kernel)
  · exact ex_short 5 (by norm_num) [false, true] (by decide) 0 3 2 5 (by decide +kernel) (by decide +kernel)
  · exact ex_short 5 (by norm_num) [false, true] (by decide) 0 0 1 6 (by decide +kernel) (by decide +kernel)
  · exact ex_short 5 (by norm_num) [false, true] (by decide) 0 2 1 7 (by decide +kernel) (by decide +kernel)
  · exact ex_short 5 (by norm_num) [false, true] (by decide) 0 4 0 8 (by decide +kernel) (by decide +kernel)
  · exact ex_short 5 (by norm_num) [false, true] (by decide) 0 1 1 9 (by decide +kernel) (by decide +kernel)
  · exact ex_short 5 (by norm_num) [false, true] (by decide) 0 3 0 10 (by decide +kernel) (by decide +kernel)

theorem case_7 (N : ℕ) (h : ((N : ℤ) - (((7 : ℕ) : ℤ) + 1)) ^ 2 < 4 * ((7 : ℕ) : ℤ)) :
    ∃ E : WeierstrassCurve (ZMod 7), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  push_cast at h
  have hlo : (3 : ℤ) ≤ N := by nlinarith
  have hhi : (N : ℤ) ≤ 13 := by nlinarith
  have hlo' : 3 ≤ N := by omega
  have hhi' : N ≤ 13 := by omega
  clear h hlo hhi
  interval_cases N
  · exact ex_short 7 (by norm_num) [true, true] (by decide) 0 0 4 3 (by decide +kernel) (by decide +kernel)
  · exact ex_short 7 (by norm_num) [true, true] (by decide) 0 0 6 4 (by decide +kernel) (by decide +kernel)
  · exact ex_short 7 (by norm_num) [true, true] (by decide) 0 1 1 5 (by decide +kernel) (by decide +kernel)
  · exact ex_short 7 (by norm_num) [true, true] (by decide) 0 1 3 6 (by decide +kernel) (by decide +kernel)
  · exact ex_short 7 (by norm_num) [true, true] (by decide) 0 0 5 7 (by decide +kernel) (by decide +kernel)
  · exact ex_short 7 (by norm_num) [true, true] (by decide) 0 1 0 8 (by decide +kernel) (by decide +kernel)
  · exact ex_short 7 (by norm_num) [true, true] (by decide) 0 0 2 9 (by decide +kernel) (by decide +kernel)
  · exact ex_short 7 (by norm_num) [true, true] (by decide) 0 1 4 10 (by decide +kernel) (by decide +kernel)
  · exact ex_short 7 (by norm_num) [true, true] (by decide) 0 1 6 11 (by decide +kernel) (by decide +kernel)
  · exact ex_short 7 (by norm_num) [true, true] (by decide) 0 0 1 12 (by decide +kernel) (by decide +kernel)
  · exact ex_short 7 (by norm_num) [true, true] (by decide) 0 0 3 13 (by decide +kernel) (by decide +kernel)

theorem case_11 (N : ℕ) (h : ((N : ℤ) - (((11 : ℕ) : ℤ) + 1)) ^ 2 < 4 * ((11 : ℕ) : ℤ)) :
    ∃ E : WeierstrassCurve (ZMod 11), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  push_cast at h
  have hlo : (6 : ℤ) ≤ N := by nlinarith
  have hhi : (N : ℤ) ≤ 18 := by nlinarith
  have hlo' : 6 ≤ N := by omega
  have hhi' : N ≤ 18 := by omega
  clear h hlo hhi
  interval_cases N
  · exact ex_short 11 (by norm_num) [true, false, true] (by decide) 0 1 8 6 (by decide +kernel) (by decide +kernel)
  · exact ex_short 11 (by norm_num) [true, false, true] (by decide) 0 2 7 7 (by decide +kernel) (by decide +kernel)
  · exact ex_short 11 (by norm_num) [true, false, true] (by decide) 0 1 9 8 (by decide +kernel) (by decide +kernel)
  · exact ex_short 11 (by norm_num) [true, false, true] (by decide) 0 1 4 9 (by decide +kernel) (by decide +kernel)
  · exact ex_short 11 (by norm_num) [true, false, true] (by decide) 0 1 10 10 (by decide +kernel) (by decide +kernel)
  · exact ex_short 11 (by norm_num) [true, false, true] (by decide) 0 1 5 11 (by decide +kernel) (by decide +kernel)
  · exact ex_short 11 (by norm_num) [true, false, true] (by decide) 0 0 1 12 (by decide +kernel) (by decide +kernel)
  · exact ex_short 11 (by norm_num) [true, false, true] (by decide) 0 1 6 13 (by decide +kernel) (by decide +kernel)
  · exact ex_short 11 (by norm_num) [true, false, true] (by decide) 0 1 1 14 (by decide +kernel) (by decide +kernel)
  · exact ex_short 11 (by norm_num) [true, false, true] (by decide) 0 1 7 15 (by decide +kernel) (by decide +kernel)
  · exact ex_short 11 (by norm_num) [true, false, true] (by decide) 0 1 2 16 (by decide +kernel) (by decide +kernel)
  · exact ex_short 11 (by norm_num) [true, false, true] (by decide) 0 2 4 17 (by decide +kernel) (by decide +kernel)
  · exact ex_short 11 (by norm_num) [true, false, true] (by decide) 0 1 3 18 (by decide +kernel) (by decide +kernel)

theorem case_13 (N : ℕ) (h : ((N : ℤ) - (((13 : ℕ) : ℤ) + 1)) ^ 2 < 4 * ((13 : ℕ) : ℤ)) :
    ∃ E : WeierstrassCurve (ZMod 13), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  push_cast at h
  have hlo : (7 : ℤ) ≤ N := by nlinarith
  have hhi : (N : ℤ) ≤ 21 := by nlinarith
  have hlo' : 7 ≤ N := by omega
  have hhi' : N ≤ 21 := by omega
  clear h hlo hhi
  interval_cases N
  · exact ex_short 13 (by norm_num) [false, true, true] (by decide) 0 0 6 7 (by decide +kernel) (by decide +kernel)
  · exact ex_short 13 (by norm_num) [false, true, true] (by decide) 0 2 1 8 (by decide +kernel) (by decide +kernel)
  · exact ex_short 13 (by norm_num) [false, true, true] (by decide) 0 0 3 9 (by decide +kernel) (by decide +kernel)
  · exact ex_short 13 (by norm_num) [false, true, true] (by decide) 0 2 0 10 (by decide +kernel) (by decide +kernel)
  · exact ex_short 13 (by norm_num) [false, true, true] (by decide) 0 7 6 11 (by decide +kernel) (by decide +kernel)
  · exact ex_short 13 (by norm_num) [false, true, true] (by decide) 0 0 1 12 (by decide +kernel) (by decide +kernel)
  · exact ex_short 13 (by norm_num) [false, true, true] (by decide) 0 1 6 13 (by decide +kernel) (by decide +kernel)
  · exact ex_short 13 (by norm_num) [false, true, true] (by decide) 0 1 4 14 (by decide +kernel) (by decide +kernel)
  · exact ex_short 13 (by norm_num) [false, true, true] (by decide) 0 2 2 15 (by decide +kernel) (by decide +kernel)
  · exact ex_short 13 (by norm_num) [false, true, true] (by decide) 0 0 5 16 (by decide +kernel) (by decide +kernel)
  · exact ex_short 13 (by norm_num) [false, true, true] (by decide) 0 2 4 17 (by decide +kernel) (by decide +kernel)
  · exact ex_short 13 (by norm_num) [false, true, true] (by decide) 0 1 1 18 (by decide +kernel) (by decide +kernel)
  · exact ex_short 13 (by norm_num) [false, true, true] (by decide) 0 0 2 19 (by decide +kernel) (by decide +kernel)
  · exact ex_short 13 (by norm_num) [false, true, true] (by decide) 0 1 0 20 (by decide +kernel) (by decide +kernel)
  · exact ex_short 13 (by norm_num) [false, true, true] (by decide) 0 0 4 21 (by decide +kernel) (by decide +kernel)

theorem case_17 (N : ℕ) (h : ((N : ℤ) - (((17 : ℕ) : ℤ) + 1)) ^ 2 < 4 * ((17 : ℕ) : ℤ)) :
    ∃ E : WeierstrassCurve (ZMod 17), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  push_cast at h
  have hlo : (10 : ℤ) ≤ N := by nlinarith
  have hhi : (N : ℤ) ≤ 26 := by nlinarith
  have hlo' : 10 ≤ N := by omega
  have hhi' : N ≤ 26 := by omega
  clear h hlo hhi
  interval_cases N
  · exact ex_short 17 (by norm_num) [false, false, false, true] (by decide) 0 6 0 10 (by decide +kernel) (by decide +kernel)
  · exact ex_short 17 (by norm_num) [false, false, false, true] (by decide) 0 2 6 11 (by decide +kernel) (by decide +kernel)
  · exact ex_short 17 (by norm_num) [false, false, false, true] (by decide) 0 1 7 12 (by decide +kernel) (by decide +kernel)
  · exact ex_short 17 (by norm_num) [false, false, false, true] (by decide) 0 6 8 13 (by decide +kernel) (by decide +kernel)
  · exact ex_short 17 (by norm_num) [false, false, false, true] (by decide) 0 1 4 14 (by decide +kernel) (by decide +kernel)
  · exact ex_short 17 (by norm_num) [false, false, false, true] (by decide) 0 1 5 15 (by decide +kernel) (by decide +kernel)
  · exact ex_short 17 (by norm_num) [false, false, false, true] (by decide) 0 1 0 16 (by decide +kernel) (by decide +kernel)
  · exact ex_short 17 (by norm_num) [false, false, false, true] (by decide) 0 1 3 17 (by decide +kernel) (by decide +kernel)
  · exact ex_short 17 (by norm_num) [false, false, false, true] (by decide) 0 0 1 18 (by decide +kernel) (by decide +kernel)
  · exact ex_short 17 (by norm_num) [false, false, false, true] (by decide) 0 2 2 19 (by decide +kernel) (by decide +kernel)
  · exact ex_short 17 (by norm_num) [false, false, false, true] (by decide) 0 1 6 20 (by decide +kernel) (by decide +kernel)
  · exact ex_short 17 (by norm_num) [false, false, false, true] (by decide) 0 2 8 21 (by decide +kernel) (by decide +kernel)
  · exact ex_short 17 (by norm_num) [false, false, false, true] (by decide) 0 2 3 22 (by decide +kernel) (by decide +kernel)
  · exact ex_short 17 (by norm_num) [false, false, false, true] (by decide) 0 3 5 23 (by decide +kernel) (by decide +kernel)
  · exact ex_short 17 (by norm_num) [false, false, false, true] (by decide) 0 1 2 24 (by decide +kernel) (by decide +kernel)
  · exact ex_short 17 (by norm_num) [false, false, false, true] (by decide) 0 1 8 25 (by decide +kernel) (by decide +kernel)
  · exact ex_short 17 (by norm_num) [false, false, false, true] (by decide) 0 3 0 26 (by decide +kernel) (by decide +kernel)

theorem case_19 (N : ℕ) (h : ((N : ℤ) - (((19 : ℕ) : ℤ) + 1)) ^ 2 < 4 * ((19 : ℕ) : ℤ)) :
    ∃ E : WeierstrassCurve (ZMod 19), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  push_cast at h
  have hlo : (12 : ℤ) ≤ N := by nlinarith
  have hhi : (N : ℤ) ≤ 28 := by nlinarith
  have hlo' : 12 ≤ N := by omega
  have hhi' : N ≤ 28 := by omega
  clear h hlo hhi
  interval_cases N
  · exact ex_short 19 (by norm_num) [true, false, false, true] (by decide) 0 0 1 12 (by decide +kernel) (by decide +kernel)
  · exact ex_short 19 (by norm_num) [true, false, false, true] (by decide) 0 0 2 13 (by decide +kernel) (by decide +kernel)
  · exact ex_short 19 (by norm_num) [true, false, false, true] (by decide) 0 1 10 14 (by decide +kernel) (by decide +kernel)
  · exact ex_short 19 (by norm_num) [true, false, false, true] (by decide) 0 1 5 15 (by decide +kernel) (by decide +kernel)
  · exact ex_short 19 (by norm_num) [true, false, false, true] (by decide) 0 1 11 16 (by decide +kernel) (by decide +kernel)
  · exact ex_short 19 (by norm_num) [true, false, false, true] (by decide) 0 2 10 17 (by decide +kernel) (by decide +kernel)
  · exact ex_short 19 (by norm_num) [true, false, false, true] (by decide) 0 1 6 18 (by decide +kernel) (by decide +kernel)
  · exact ex_short 19 (by norm_num) [true, false, false, true] (by decide) 0 0 10 19 (by decide +kernel) (by decide +kernel)
  · exact ex_short 19 (by norm_num) [true, false, false, true] (by decide) 0 1 0 20 (by decide +kernel) (by decide +kernel)
  · exact ex_short 19 (by norm_num) [true, false, false, true] (by decide) 0 0 4 21 (by decide +kernel) (by decide +kernel)
  · exact ex_short 19 (by norm_num) [true, false, false, true] (by decide) 0 1 12 22 (by decide +kernel) (by decide +kernel)
  · exact ex_short 19 (by norm_num) [true, false, false, true] (by decide) 0 2 9 23 (by decide +kernel) (by decide +kernel)
  · exact ex_short 19 (by norm_num) [true, false, false, true] (by decide) 0 1 8 24 (by decide +kernel) (by decide +kernel)
  · exact ex_short 19 (by norm_num) [true, false, false, true] (by decide) 0 1 14 25 (by decide +kernel) (by decide +kernel)
  · exact ex_short 19 (by norm_num) [true, false, false, true] (by decide) 0 1 9 26 (by decide +kernel) (by decide +kernel)
  · exact ex_short 19 (by norm_num) [true, false, false, true] (by decide) 0 0 5 27 (by decide +kernel) (by decide +kernel)
  · exact ex_short 19 (by norm_num) [true, false, false, true] (by decide) 0 0 8 28 (by decide +kernel) (by decide +kernel)

theorem case_23 (N : ℕ) (h : ((N : ℤ) - (((23 : ℕ) : ℤ) + 1)) ^ 2 < 4 * ((23 : ℕ) : ℤ)) :
    ∃ E : WeierstrassCurve (ZMod 23), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  push_cast at h
  have hlo : (15 : ℤ) ≤ N := by nlinarith
  have hhi : (N : ℤ) ≤ 33 := by nlinarith
  have hlo' : 15 ≤ N := by omega
  have hhi' : N ≤ 33 := by omega
  clear h hlo hhi
  interval_cases N
  · exact ex_short 23 (by norm_num) [true, true, false, true] (by decide) 0 1 12 15 (by decide +kernel) (by decide +kernel)
  · exact ex_short 23 (by norm_num) [true, true, false, true] (by decide) 0 1 13 16 (by decide +kernel) (by decide +kernel)
  · exact ex_short 23 (by norm_num) [true, true, false, true] (by decide) 0 5 22 17 (by decide +kernel) (by decide +kernel)
  · exact ex_short 23 (by norm_num) [true, true, false, true] (by decide) 0 1 7 18 (by decide +kernel) (by decide +kernel)
  · exact ex_short 23 (by norm_num) [true, true, false, true] (by decide) 0 1 19 19 (by decide +kernel) (by decide +kernel)
  · exact ex_short 23 (by norm_num) [true, true, false, true] (by decide) 0 1 9 20 (by decide +kernel) (by decide +kernel)
  · exact ex_short 23 (by norm_num) [true, true, false, true] (by decide) 0 1 6 21 (by decide +kernel) (by decide +kernel)
  · exact ex_short 23 (by norm_num) [true, true, false, true] (by decide) 0 1 5 22 (by decide +kernel) (by decide +kernel)
  · exact ex_short 23 (by norm_num) [true, true, false, true] (by decide) 0 5 3 23 (by decide +kernel) (by decide +kernel)
  · exact ex_short 23 (by norm_num) [true, true, false, true] (by decide) 0 0 1 24 (by decide +kernel) (by decide +kernel)
  · exact ex_short 23 (by norm_num) [true, true, false, true] (by decide) 0 5 9 25 (by decide +kernel) (by decide +kernel)
  · exact ex_short 23 (by norm_num) [true, true, false, true] (by decide) 0 1 18 26 (by decide +kernel) (by decide +kernel)
  · exact ex_short 23 (by norm_num) [true, true, false, true] (by decide) 0 1 3 27 (by decide +kernel) (by decide +kernel)
  · exact ex_short 23 (by norm_num) [true, true, false, true] (by decide) 0 1 1 28 (by decide +kernel) (by decide +kernel)
  · exact ex_short 23 (by norm_num) [true, true, false, true] (by decide) 0 1 4 29 (by decide +kernel) (by decide +kernel)
  · exact ex_short 23 (by norm_num) [true, true, false, true] (by decide) 0 1 16 30 (by decide +kernel) (by decide +kernel)
  · exact ex_short 23 (by norm_num) [true, true, false, true] (by decide) 0 5 1 31 (by decide +kernel) (by decide +kernel)
  · exact ex_short 23 (by norm_num) [true, true, false, true] (by decide) 0 1 10 32 (by decide +kernel) (by decide +kernel)
  · exact ex_short 23 (by norm_num) [true, true, false, true] (by decide) 0 1 11 33 (by decide +kernel) (by decide +kernel)

theorem case_29 (N : ℕ) (h : ((N : ℤ) - (((29 : ℕ) : ℤ) + 1)) ^ 2 < 4 * ((29 : ℕ) : ℤ)) :
    ∃ E : WeierstrassCurve (ZMod 29), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  push_cast at h
  have hlo : (20 : ℤ) ≤ N := by nlinarith
  have hhi : (N : ℤ) ≤ 40 := by nlinarith
  have hlo' : 20 ≤ N := by omega
  have hhi' : N ≤ 40 := by omega
  clear h hlo hhi
  interval_cases N
  · exact ex_short 29 (by norm_num) [false, true, true, true] (by decide) 0 1 0 20 (by decide +kernel) (by decide +kernel)
  · exact ex_short 29 (by norm_num) [false, true, true, true] (by decide) 0 2 2 21 (by decide +kernel) (by decide +kernel)
  · exact ex_short 29 (by norm_num) [false, true, true, true] (by decide) 0 1 13 22 (by decide +kernel) (by decide +kernel)
  · exact ex_short 29 (by norm_num) [false, true, true, true] (by decide) 0 1 12 23 (by decide +kernel) (by decide +kernel)
  · exact ex_short 29 (by norm_num) [false, true, true, true] (by decide) 0 1 2 24 (by decide +kernel) (by decide +kernel)
  · exact ex_short 29 (by norm_num) [false, true, true, true] (by decide) 0 4 2 25 (by decide +kernel) (by decide +kernel)
  · exact ex_short 29 (by norm_num) [false, true, true, true] (by decide) 0 2 0 26 (by decide +kernel) (by decide +kernel)
  · exact ex_short 29 (by norm_num) [false, true, true, true] (by decide) 0 4 3 27 (by decide +kernel) (by decide +kernel)
  · exact ex_short 29 (by norm_num) [false, true, true, true] (by decide) 0 1 10 28 (by decide +kernel) (by decide +kernel)
  · exact ex_short 29 (by norm_num) [false, true, true, true] (by decide) 0 1 11 29 (by decide +kernel) (by decide +kernel)
  · exact ex_short 29 (by norm_num) [false, true, true, true] (by decide) 0 0 1 30 (by decide +kernel) (by decide +kernel)
  · exact ex_short 29 (by norm_num) [false, true, true, true] (by decide) 0 4 1 31 (by decide +kernel) (by decide +kernel)
  · exact ex_short 29 (by norm_num) [false, true, true, true] (by decide) 0 2 6 32 (by decide +kernel) (by decide +kernel)
  · exact ex_short 29 (by norm_num) [false, true, true, true] (by decide) 0 1 4 33 (by decide +kernel) (by decide +kernel)
  · exact ex_short 29 (by norm_num) [false, true, true, true] (by decide) 0 1 14 34 (by decide +kernel) (by decide +kernel)
  · exact ex_short 29 (by norm_num) [false, true, true, true] (by decide) 0 1 7 35 (by decide +kernel) (by decide +kernel)
  · exact ex_short 29 (by norm_num) [false, true, true, true] (by decide) 0 1 1 36 (by decide +kernel) (by decide +kernel)
  · exact ex_short 29 (by norm_num) [false, true, true, true] (by decide) 0 4 9 37 (by decide +kernel) (by decide +kernel)
  · exact ex_short 29 (by norm_num) [false, true, true, true] (by decide) 0 1 6 38 (by decide +kernel) (by decide +kernel)
  · exact ex_short 29 (by norm_num) [false, true, true, true] (by decide) 0 2 13 39 (by decide +kernel) (by decide +kernel)
  · exact ex_short 29 (by norm_num) [false, true, true, true] (by decide) 0 4 0 40 (by decide +kernel) (by decide +kernel)

theorem case_31 (N : ℕ) (h : ((N : ℤ) - (((31 : ℕ) : ℤ) + 1)) ^ 2 < 4 * ((31 : ℕ) : ℤ)) :
    ∃ E : WeierstrassCurve (ZMod 31), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  push_cast at h
  have hlo : (21 : ℤ) ≤ N := by nlinarith
  have hhi : (N : ℤ) ≤ 43 := by nlinarith
  have hlo' : 21 ≤ N := by omega
  have hhi' : N ≤ 43 := by omega
  clear h hlo hhi
  interval_cases N
  · exact ex_short 31 (by norm_num) [true, true, true, true] (by decide) 0 0 7 21 (by decide +kernel) (by decide +kernel)
  · exact ex_short 31 (by norm_num) [true, true, true, true] (by decide) 0 1 21 22 (by decide +kernel) (by decide +kernel)
  · exact ex_short 31 (by norm_num) [true, true, true, true] (by decide) 0 1 28 23 (by decide +kernel) (by decide +kernel)
  · exact ex_short 31 (by norm_num) [true, true, true, true] (by decide) 0 1 2 24 (by decide +kernel) (by decide +kernel)
  · exact ex_short 31 (by norm_num) [true, true, true, true] (by decide) 0 0 11 25 (by decide +kernel) (by decide +kernel)
  · exact ex_short 31 (by norm_num) [true, true, true, true] (by decide) 0 1 4 26 (by decide +kernel) (by decide +kernel)
  · exact ex_short 31 (by norm_num) [true, true, true, true] (by decide) 0 1 12 27 (by decide +kernel) (by decide +kernel)
  · exact ex_short 31 (by norm_num) [true, true, true, true] (by decide) 0 0 15 28 (by decide +kernel) (by decide +kernel)
  · exact ex_short 31 (by norm_num) [true, true, true, true] (by decide) 0 1 23 29 (by decide +kernel) (by decide +kernel)
  · exact ex_short 31 (by norm_num) [true, true, true, true] (by decide) 0 1 18 30 (by decide +kernel) (by decide +kernel)
  · exact ex_short 31 (by norm_num) [true, true, true, true] (by decide) 0 1 16 31 (by decide +kernel) (by decide +kernel)
  · exact ex_short 31 (by norm_num) [true, true, true, true] (by decide) 0 1 0 32 (by decide +kernel) (by decide +kernel)
  · exact ex_short 31 (by norm_num) [true, true, true, true] (by decide) 0 1 15 33 (by decide +kernel) (by decide +kernel)
  · exact ex_short 31 (by norm_num) [true, true, true, true] (by decide) 0 1 13 34 (by decide +kernel) (by decide +kernel)
  · exact ex_short 31 (by norm_num) [true, true, true, true] (by decide) 0 1 8 35 (by decide +kernel) (by decide +kernel)
  · exact ex_short 31 (by norm_num) [true, true, true, true] (by decide) 0 0 1 36 (by decide +kernel) (by decide +kernel)
  · exact ex_short 31 (by norm_num) [true, true, true, true] (by decide) 0 1 19 37 (by decide +kernel) (by decide +kernel)
  · exact ex_short 31 (by norm_num) [true, true, true, true] (by decide) 0 1 27 38 (by decide +kernel) (by decide +kernel)
  · exact ex_short 31 (by norm_num) [true, true, true, true] (by decide) 0 0 5 39 (by decide +kernel) (by decide +kernel)
  · exact ex_short 31 (by norm_num) [true, true, true, true] (by decide) 0 1 29 40 (by decide +kernel) (by decide +kernel)
  · exact ex_short 31 (by norm_num) [true, true, true, true] (by decide) 0 1 3 41 (by decide +kernel) (by decide +kernel)
  · exact ex_short 31 (by norm_num) [true, true, true, true] (by decide) 0 1 10 42 (by decide +kernel) (by decide +kernel)
  · exact ex_short 31 (by norm_num) [true, true, true, true] (by decide) 0 0 3 43 (by decide +kernel) (by decide +kernel)

theorem case_37 (N : ℕ) (h : ((N : ℤ) - (((37 : ℕ) : ℤ) + 1)) ^ 2 < 4 * ((37 : ℕ) : ℤ)) :
    ∃ E : WeierstrassCurve (ZMod 37), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  push_cast at h
  have hlo : (26 : ℤ) ≤ N := by nlinarith
  have hhi : (N : ℤ) ≤ 50 := by nlinarith
  have hlo' : 26 ≤ N := by omega
  have hhi' : N ≤ 50 := by omega
  clear h hlo hhi
  interval_cases N
  · exact ex_short 37 (by norm_num) [false, true, false, false, true] (by decide) 0 5 0 26 (by decide +kernel) (by decide +kernel)
  · exact ex_short 37 (by norm_num) [false, true, false, false, true] (by decide) 0 0 9 27 (by decide +kernel) (by decide +kernel)
  · exact ex_short 37 (by norm_num) [false, true, false, false, true] (by decide) 0 0 6 28 (by decide +kernel) (by decide +kernel)
  · exact ex_short 37 (by norm_num) [false, true, false, false, true] (by decide) 0 1 12 29 (by decide +kernel) (by decide +kernel)
  · exact ex_short 37 (by norm_num) [false, true, false, false, true] (by decide) 0 2 2 30 (by decide +kernel) (by decide +kernel)
  · exact ex_short 37 (by norm_num) [false, true, false, false, true] (by decide) 0 2 8 31 (by decide +kernel) (by decide +kernel)
  · exact ex_short 37 (by norm_num) [false, true, false, false, true] (by decide) 0 3 6 32 (by decide +kernel) (by decide +kernel)
  · exact ex_short 37 (by norm_num) [false, true, false, false, true] (by decide) 0 1 13 33 (by decide +kernel) (by decide +kernel)
  · exact ex_short 37 (by norm_num) [false, true, false, false, true] (by decide) 0 1 18 34 (by decide +kernel) (by decide +kernel)
  · exact ex_short 37 (by norm_num) [false, true, false, false, true] (by decide) 0 1 8 35 (by decide +kernel) (by decide +kernel)
  · exact ex_short 37 (by norm_num) [false, true, false, false, true] (by decide) 0 1 0 36 (by decide +kernel) (by decide +kernel)
  · exact ex_short 37 (by norm_num) [false, true, false, false, true] (by decide) 0 0 5 37 (by decide +kernel) (by decide +kernel)
  · exact ex_short 37 (by norm_num) [false, true, false, false, true] (by decide) 0 1 5 38 (by decide +kernel) (by decide +kernel)
  · exact ex_short 37 (by norm_num) [false, true, false, false, true] (by decide) 0 0 3 39 (by decide +kernel) (by decide +kernel)
  · exact ex_short 37 (by norm_num) [false, true, false, false, true] (by decide) 0 1 2 40 (by decide +kernel) (by decide +kernel)
  · exact ex_short 37 (by norm_num) [false, true, false, false, true] (by decide) 0 1 16 41 (by decide +kernel) (by decide +kernel)
  · exact ex_short 37 (by norm_num) [false, true, false, false, true] (by decide) 0 1 9 42 (by decide +kernel) (by decide +kernel)
  · exact ex_short 37 (by norm_num) [false, true, false, false, true] (by decide) 0 2 9 43 (by decide +kernel) (by decide +kernel)
  · exact ex_short 37 (by norm_num) [false, true, false, false, true] (by decide) 0 1 7 44 (by decide +kernel) (by decide +kernel)
  · exact ex_short 37 (by norm_num) [false, true, false, false, true] (by decide) 0 2 14 45 (by decide +kernel) (by decide +kernel)
  · exact ex_short 37 (by norm_num) [false, true, false, false, true] (by decide) 0 1 11 46 (by decide +kernel) (by decide +kernel)
  · exact ex_short 37 (by norm_num) [false, true, false, false, true] (by decide) 0 3 15 47 (by decide +kernel) (by decide +kernel)
  · exact ex_short 37 (by norm_num) [false, true, false, false, true] (by decide) 0 0 1 48 (by decide +kernel) (by decide +kernel)
  · exact ex_short 37 (by norm_num) [false, true, false, false, true] (by decide) 0 0 2 49 (by decide +kernel) (by decide +kernel)
  · exact ex_short 37 (by norm_num) [false, true, false, false, true] (by decide) 0 2 0 50 (by decide +kernel) (by decide +kernel)

theorem case_41 (N : ℕ) (h : ((N : ℤ) - (((41 : ℕ) : ℤ) + 1)) ^ 2 < 4 * ((41 : ℕ) : ℤ)) :
    ∃ E : WeierstrassCurve (ZMod 41), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  push_cast at h
  have hlo : (30 : ℤ) ≤ N := by nlinarith
  have hhi : (N : ℤ) ≤ 54 := by nlinarith
  have hlo' : 30 ≤ N := by omega
  have hhi' : N ≤ 54 := by omega
  clear h hlo hhi
  interval_cases N
  · exact ex_short 41 (by norm_num) [false, false, true, false, true] (by decide) 0 1 17 30 (by decide +kernel) (by decide +kernel)
  · exact ex_short 41 (by norm_num) [false, false, true, false, true] (by decide) 0 2 17 31 (by decide +kernel) (by decide +kernel)
  · exact ex_short 41 (by norm_num) [false, false, true, false, true] (by decide) 0 1 0 32 (by decide +kernel) (by decide +kernel)
  · exact ex_short 41 (by norm_num) [false, false, true, false, true] (by decide) 0 2 15 33 (by decide +kernel) (by decide +kernel)
  · exact ex_short 41 (by norm_num) [false, false, true, false, true] (by decide) 0 3 0 34 (by decide +kernel) (by decide +kernel)
  · exact ex_short 41 (by norm_num) [false, false, true, false, true] (by decide) 0 1 1 35 (by decide +kernel) (by decide +kernel)
  · exact ex_short 41 (by norm_num) [false, false, true, false, true] (by decide) 0 1 13 36 (by decide +kernel) (by decide +kernel)
  · exact ex_short 41 (by norm_num) [false, false, true, false, true] (by decide) 0 2 6 37 (by decide +kernel) (by decide +kernel)
  · exact ex_short 41 (by norm_num) [false, false, true, false, true] (by decide) 0 1 7 38 (by decide +kernel) (by decide +kernel)
  · exact ex_short 41 (by norm_num) [false, false, true, false, true] (by decide) 0 1 3 39 (by decide +kernel) (by decide +kernel)
  · exact ex_short 41 (by norm_num) [false, false, true, false, true] (by decide) 0 1 2 40 (by decide +kernel) (by decide +kernel)
  · exact ex_short 41 (by norm_num) [false, false, true, false, true] (by decide) 0 3 8 41 (by decide +kernel) (by decide +kernel)
  · exact ex_short 41 (by norm_num) [false, false, true, false, true] (by decide) 0 0 1 42 (by decide +kernel) (by decide +kernel)
  · exact ex_short 41 (by norm_num) [false, false, true, false, true] (by decide) 0 6 15 43 (by decide +kernel) (by decide +kernel)
  · exact ex_short 41 (by norm_num) [false, false, true, false, true] (by decide) 0 1 14 44 (by decide +kernel) (by decide +kernel)
  · exact ex_short 41 (by norm_num) [false, false, true, false, true] (by decide) 0 1 6 45 (by decide +kernel) (by decide +kernel)
  · exact ex_short 41 (by norm_num) [false, false, true, false, true] (by decide) 0 2 8 46 (by decide +kernel) (by decide +kernel)
  · exact ex_short 41 (by norm_num) [false, false, true, false, true] (by decide) 0 1 5 47 (by decide +kernel) (by decide +kernel)
  · exact ex_short 41 (by norm_num) [false, false, true, false, true] (by decide) 0 1 10 48 (by decide +kernel) (by decide +kernel)
  · exact ex_short 41 (by norm_num) [false, false, true, false, true] (by decide) 0 2 7 49 (by decide +kernel) (by decide +kernel)
  · exact ex_short 41 (by norm_num) [false, false, true, false, true] (by decide) 0 3 4 50 (by decide +kernel) (by decide +kernel)
  · exact ex_short 41 (by norm_num) [false, false, true, false, true] (by decide) 0 1 8 51 (by decide +kernel) (by decide +kernel)
  · exact ex_short 41 (by norm_num) [false, false, true, false, true] (by decide) 0 2 0 52 (by decide +kernel) (by decide +kernel)
  · exact ex_short 41 (by norm_num) [false, false, true, false, true] (by decide) 0 1 20 53 (by decide +kernel) (by decide +kernel)
  · exact ex_short 41 (by norm_num) [false, false, true, false, true] (by decide) 0 2 4 54 (by decide +kernel) (by decide +kernel)

theorem case_43 (N : ℕ) (h : ((N : ℤ) - (((43 : ℕ) : ℤ) + 1)) ^ 2 < 4 * ((43 : ℕ) : ℤ)) :
    ∃ E : WeierstrassCurve (ZMod 43), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  push_cast at h
  have hlo : (31 : ℤ) ≤ N := by nlinarith
  have hhi : (N : ℤ) ≤ 57 := by nlinarith
  have hlo' : 31 ≤ N := by omega
  have hhi' : N ≤ 57 := by omega
  clear h hlo hhi
  interval_cases N
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 0 7 31 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 2 20 32 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 1 35 33 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 1 1 34 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 1 12 35 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 0 1 36 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 1 5 37 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 1 9 38 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 0 6 39 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 1 25 40 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 1 40 41 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 1 30 42 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 1 14 43 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 1 0 44 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 1 11 45 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 1 13 46 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 1 3 47 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 1 2 48 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 0 3 49 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 1 23 50 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 1 19 51 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 0 2 52 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 1 31 53 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 1 15 54 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 1 8 55 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 2 1 56 (by decide +kernel) (by decide +kernel)
  · exact ex_short 43 (by norm_num) [true, false, true, false, true] (by decide) 0 0 9 57 (by decide +kernel) (by decide +kernel)

theorem case_47 (N : ℕ) (h : ((N : ℤ) - (((47 : ℕ) : ℤ) + 1)) ^ 2 < 4 * ((47 : ℕ) : ℤ)) :
    ∃ E : WeierstrassCurve (ZMod 47), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  push_cast at h
  have hlo : (35 : ℤ) ≤ N := by nlinarith
  have hhi : (N : ℤ) ≤ 61 := by nlinarith
  have hlo' : 35 ≤ N := by omega
  have hhi' : N ≤ 61 := by omega
  clear h hlo hhi
  interval_cases N
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 1 9 35 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 1 14 36 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 1 43 37 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 1 36 38 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 5 4 39 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 1 16 40 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 1 12 41 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 1 5 42 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 5 39 43 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 1 41 44 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 1 18 45 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 1 10 46 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 1 39 47 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 0 1 48 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 1 8 49 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 1 13 50 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 1 7 51 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 1 6 52 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 5 8 53 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 1 3 54 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 1 27 55 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 1 2 56 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 5 1 57 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 1 11 58 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 1 4 59 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 1 1 60 (by decide +kernel) (by decide +kernel)
  · exact ex_short 47 (by norm_num) [true, true, true, false, true] (by decide) 0 1 38 61 (by decide +kernel) (by decide +kernel)

theorem case_53 (N : ℕ) (h : ((N : ℤ) - (((53 : ℕ) : ℤ) + 1)) ^ 2 < 4 * ((53 : ℕ) : ℤ)) :
    ∃ E : WeierstrassCurve (ZMod 53), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  push_cast at h
  have hlo : (40 : ℤ) ≤ N := by nlinarith
  have hhi : (N : ℤ) ≤ 68 := by nlinarith
  have hlo' : 40 ≤ N := by omega
  have hhi' : N ≤ 68 := by omega
  clear h hlo hhi
  interval_cases N
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 1 12 40 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 5 13 41 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 1 20 42 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 1 18 43 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 2 16 44 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 2 11 45 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 2 2 46 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 4 11 47 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 1 2 48 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 5 3 49 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 1 22 50 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 1 5 51 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 1 15 52 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 4 7 53 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 0 1 54 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 1 19 55 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 1 21 56 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 1 14 57 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 1 1 58 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 2 1 59 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 1 7 60 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 1 8 61 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 5 1 62 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 1 11 63 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 1 6 64 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 1 26 65 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 2 12 66 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 2 22 67 (by decide +kernel) (by decide +kernel)
  · exact ex_short 53 (by norm_num) [false, true, false, true, true] (by decide) 0 1 0 68 (by decide +kernel) (by decide +kernel)

theorem case_59 (N : ℕ) (h : ((N : ℤ) - (((59 : ℕ) : ℤ) + 1)) ^ 2 < 4 * ((59 : ℕ) : ℤ)) :
    ∃ E : WeierstrassCurve (ZMod 59), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  push_cast at h
  have hlo : (45 : ℤ) ≤ N := by nlinarith
  have hhi : (N : ℤ) ≤ 75 := by nlinarith
  have hlo' : 45 ≤ N := by omega
  have hhi' : N ≤ 75 := by omega
  clear h hlo hhi
  interval_cases N
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 2 37 45 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 2 31 46 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 1 43 47 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 1 4 48 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 1 22 49 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 1 10 50 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 1 6 51 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 1 15 52 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 1 46 53 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 1 20 54 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 1 3 55 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 1 8 56 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 1 54 57 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 1 17 58 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 2 23 59 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 0 1 60 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 2 25 61 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 1 26 62 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 1 1 63 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 1 9 64 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 1 24 65 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 1 7 66 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 1 13 67 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 1 44 68 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 1 21 69 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 1 36 70 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 1 37 71 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 1 19 72 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 1 16 73 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 2 9 74 (by decide +kernel) (by decide +kernel)
  · exact ex_short 59 (by norm_num) [true, false, true, true, true] (by decide) 0 2 22 75 (by decide +kernel) (by decide +kernel)

theorem case_61 (N : ℕ) (h : ((N : ℤ) - (((61 : ℕ) : ℤ) + 1)) ^ 2 < 4 * ((61 : ℕ) : ℤ)) :
    ∃ E : WeierstrassCurve (ZMod 61), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  push_cast at h
  have hlo : (47 : ℤ) ≤ N := by nlinarith
  have hhi : (N : ℤ) ≤ 77 := by nlinarith
  have hlo' : 47 ≤ N := by omega
  have hhi' : N ≤ 77 := by omega
  clear h hlo hhi
  interval_cases N
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 2 19 47 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 0 1 48 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 0 10 49 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 1 1 50 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 2 23 51 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 1 0 52 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 3 17 53 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 1 18 54 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 1 3 55 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 2 27 56 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 1 4 57 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 1 16 58 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 2 5 59 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 1 11 60 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 0 2 61 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 1 30 62 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 0 5 63 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 1 10 64 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 2 29 65 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 1 13 66 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 1 19 67 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 1 2 68 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 3 1 69 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 1 5 70 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 1 12 71 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 1 14 72 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 1 9 73 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 2 0 74 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 0 4 75 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 0 8 76 (by decide +kernel) (by decide +kernel)
  · exact ex_short 61 (by norm_num) [false, true, true, true, true] (by decide) 0 6 29 77 (by decide +kernel) (by decide +kernel)

theorem case_67 (N : ℕ) (h : ((N : ℤ) - (((67 : ℕ) : ℤ) + 1)) ^ 2 < 4 * ((67 : ℕ) : ℤ)) :
    ∃ E : WeierstrassCurve (ZMod 67), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  push_cast at h
  have hlo : (52 : ℤ) ≤ N := by nlinarith
  have hhi : (N : ℤ) ≤ 84 := by nlinarith
  have hlo' : 52 ≤ N := by omega
  have hhi' : N ≤ 84 := by omega
  clear h hlo hhi
  interval_cases N
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 0 3 52 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 2 53 53 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 1 11 54 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 1 6 55 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 1 1 56 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 0 4 57 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 1 7 58 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 1 41 59 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 1 29 60 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 1 33 61 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 1 9 62 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 0 6 63 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 1 15 64 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 1 3 65 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 1 23 66 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 1 14 67 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 1 0 68 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 1 53 69 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 1 12 70 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 1 24 71 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 1 2 72 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 0 2 73 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 1 17 74 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 1 34 75 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 1 5 76 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 1 26 77 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 1 10 78 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 0 7 79 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 1 19 80 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 1 18 81 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 1 25 82 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 2 14 83 (by decide +kernel) (by decide +kernel)
  · exact ex_short 67 (by norm_num) [true, false, false, false, false, true] (by decide) 0 0 1 84 (by decide +kernel) (by decide +kernel)

theorem case_71 (N : ℕ) (h : ((N : ℤ) - (((71 : ℕ) : ℤ) + 1)) ^ 2 < 4 * ((71 : ℕ) : ℤ)) :
    ∃ E : WeierstrassCurve (ZMod 71), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  push_cast at h
  have hlo : (56 : ℤ) ≤ N := by nlinarith
  have hhi : (N : ℤ) ≤ 88 := by nlinarith
  have hlo' : 56 ≤ N := by omega
  have hhi' : N ≤ 88 := by omega
  clear h hlo hhi
  interval_cases N
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 62 56 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 25 57 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 7 18 58 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 1 59 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 44 60 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 7 44 61 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 16 62 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 56 63 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 3 64 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 63 65 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 11 66 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 33 67 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 5 68 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 24 69 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 4 70 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 39 71 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 0 1 72 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 17 73 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 67 74 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 29 75 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 12 76 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 14 77 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 22 78 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 8 79 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 2 80 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 13 81 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 10 82 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 7 27 83 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 6 84 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 70 85 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 7 35 86 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 34 87 (by decide +kernel) (by decide +kernel)
  · exact ex_short 71 (by norm_num) [true, true, false, false, false, true] (by decide) 0 1 9 88 (by decide +kernel) (by decide +kernel)

theorem case_73 (N : ℕ) (h : ((N : ℤ) - (((73 : ℕ) : ℤ) + 1)) ^ 2 < 4 * ((73 : ℕ) : ℤ)) :
    ∃ E : WeierstrassCurve (ZMod 73), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  push_cast at h
  have hlo : (57 : ℤ) ≤ N := by nlinarith
  have hhi : (N : ℤ) ≤ 91 := by nlinarith
  have hlo' : 57 ≤ N := by omega
  have hhi' : N ≤ 91 := by omega
  clear h hlo hhi
  interval_cases N
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 0 4 57 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 1 23 58 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 1 31 59 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 1 5 60 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 3 33 61 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 1 30 62 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 1 17 63 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 0 7 64 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 1 21 65 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 1 19 66 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 0 13 67 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 3 0 68 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 1 6 69 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 1 24 70 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 3 22 71 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 1 1 72 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 3 31 73 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 1 14 74 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 1 25 75 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 1 22 76 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 1 27 77 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 1 11 78 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 3 13 79 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 1 0 80 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 0 2 81 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 1 7 82 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 1 13 83 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 0 1 84 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 1 26 85 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 3 8 86 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 1 4 87 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 1 16 88 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 3 18 89 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 3 11 90 (by decide +kernel) (by decide +kernel)
  · exact ex_short 73 (by norm_num) [false, false, true, false, false, true] (by decide) 0 0 5 91 (by decide +kernel) (by decide +kernel)

theorem case_79 (N : ℕ) (h : ((N : ℤ) - (((79 : ℕ) : ℤ) + 1)) ^ 2 < 4 * ((79 : ℕ) : ℤ)) :
    ∃ E : WeierstrassCurve (ZMod 79), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  push_cast at h
  have hlo : (63 : ℤ) ≤ N := by nlinarith
  have hhi : (N : ℤ) ≤ 97 := by nlinarith
  have hlo' : 63 ≤ N := by omega
  have hhi' : N ≤ 97 := by omega
  clear h hlo hhi
  interval_cases N
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 0 2 63 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 1 2 64 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 3 20 65 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 1 30 66 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 0 6 67 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 1 64 68 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 1 19 69 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 1 29 70 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 1 31 71 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 1 7 72 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 3 10 73 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 1 45 74 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 1 22 75 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 0 12 76 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 1 20 77 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 3 30 78 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 1 14 79 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 1 0 80 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 1 26 81 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 3 15 82 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 1 37 83 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 0 1 84 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 1 9 85 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 1 1 86 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 3 52 87 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 1 4 88 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 1 48 89 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 1 23 90 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 1 21 91 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 1 11 92 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 0 4 93 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 1 12 94 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 3 6 95 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 1 77 96 (by decide +kernel) (by decide +kernel)
  · exact ex_short 79 (by norm_num) [true, true, true, false, false, true] (by decide) 0 0 3 97 (by decide +kernel) (by decide +kernel)

theorem case_83 (N : ℕ) (h : ((N : ℤ) - (((83 : ℕ) : ℤ) + 1)) ^ 2 < 4 * ((83 : ℕ) : ℤ)) :
    ∃ E : WeierstrassCurve (ZMod 83), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  push_cast at h
  have hlo : (66 : ℤ) ≤ N := by nlinarith
  have hhi : (N : ℤ) ≤ 102 := by nlinarith
  have hlo' : 66 ≤ N := by omega
  have hhi' : N ≤ 102 := by omega
  clear h hlo hhi
  interval_cases N
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 2 64 66 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 2 55 67 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 33 68 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 21 69 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 4 70 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 2 43 71 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 6 72 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 35 73 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 45 74 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 20 75 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 2 76 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 24 77 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 3 78 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 7 79 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 11 80 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 5 81 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 16 82 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 2 57 83 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 0 1 84 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 2 5 85 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 67 86 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 32 87 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 15 88 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 75 89 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 1 90 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 54 91 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 14 92 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 17 93 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 38 94 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 12 95 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 13 96 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 2 40 97 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 25 98 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 62 99 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 1 23 100 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 2 28 101 (by decide +kernel) (by decide +kernel)
  · exact ex_short 83 (by norm_num) [true, false, false, true, false, true] (by decide) 0 2 19 102 (by decide +kernel) (by decide +kernel)

theorem case_89 (N : ℕ) (h : ((N : ℤ) - (((89 : ℕ) : ℤ) + 1)) ^ 2 < 4 * ((89 : ℕ) : ℤ)) :
    ∃ E : WeierstrassCurve (ZMod 89), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  push_cast at h
  have hlo : (72 : ℤ) ≤ N := by nlinarith
  have hhi : (N : ℤ) ≤ 108 := by nlinarith
  have hlo' : 72 ≤ N := by omega
  have hhi' : N ≤ 108 := by omega
  clear h hlo hhi
  interval_cases N
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 3 27 72 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 38 73 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 3 7 74 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 17 75 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 21 76 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 13 4 77 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 33 78 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 3 42 79 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 0 80 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 27 81 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 12 82 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 3 22 83 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 20 84 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 3 10 85 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 30 86 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 11 87 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 25 88 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 3 5 89 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 0 1 90 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 19 91 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 14 92 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 23 93 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 16 94 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 37 95 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 2 96 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 42 97 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 6 98 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 3 41 99 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 1 100 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 9 101 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 15 102 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 3 18 103 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 32 104 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 4 105 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 24 106 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 5 39 107 (by decide +kernel) (by decide +kernel)
  · exact ex_short 89 (by norm_num) [false, false, true, true, false, true] (by decide) 0 1 8 108 (by decide +kernel) (by decide +kernel)

theorem case_97 (N : ℕ) (h : ((N : ℤ) - (((97 : ℕ) : ℤ) + 1)) ^ 2 < 4 * ((97 : ℕ) : ℤ)) :
    ∃ E : WeierstrassCurve (ZMod 97), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  push_cast at h
  have hlo : (79 : ℤ) ≤ N := by nlinarith
  have hhi : (N : ℤ) ≤ 117 := by nlinarith
  have hlo' : 79 ≤ N := by omega
  have hhi' : N ≤ 117 := by omega
  clear h hlo hhi
  interval_cases N
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 0 5 79 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 1 0 80 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 1 7 81 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 1 23 82 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 7 27 83 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 0 1 84 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 1 46 85 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 1 40 86 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 1 25 87 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 2 4 88 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 1 4 89 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 1 9 90 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 1 24 91 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 1 28 92 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 0 4 93 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 1 21 94 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 1 48 95 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 1 10 96 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 1 1 97 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 1 22 98 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 2 13 99 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 1 17 100 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 2 14 101 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 2 6 102 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 0 10 103 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 1 2 104 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 1 11 105 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 1 31 106 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 2 15 107 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 1 14 108 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 2 21 109 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 1 37 110 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 2 27 111 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 0 19 112 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 5 20 113 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 1 41 114 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 1 27 115 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 1 6 116 (by decide +kernel) (by decide +kernel)
  · exact ex_short 97 (by norm_num) [false, false, false, false, true, true] (by decide) 0 0 2 117 (by decide +kernel) (by decide +kernel)

end HasseAux

theorem solution (p : ℕ) [Fact p.Prime] (hp : p ≤ 100)
    (N : ℕ) (hN : |(N : ℝ) - ((p : ℝ) + 1)| < 2 * Real.sqrt (p : ℝ)) :
    ∃ E : WeierstrassCurve (ZMod p), E.IsElliptic ∧ Nat.card E.toAffine.Point = N := by
  have hw := HasseAux.window p N hN
  have hpr : p.Prime := Fact.out
  clear hN
  interval_cases p
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact HasseAux.case_2 N hw
  · exact HasseAux.case_3 N hw
  · exact absurd hpr (by norm_num)
  · exact HasseAux.case_5 N hw
  · exact absurd hpr (by norm_num)
  · exact HasseAux.case_7 N hw
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact HasseAux.case_11 N hw
  · exact absurd hpr (by norm_num)
  · exact HasseAux.case_13 N hw
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact HasseAux.case_17 N hw
  · exact absurd hpr (by norm_num)
  · exact HasseAux.case_19 N hw
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact HasseAux.case_23 N hw
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact HasseAux.case_29 N hw
  · exact absurd hpr (by norm_num)
  · exact HasseAux.case_31 N hw
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact HasseAux.case_37 N hw
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact HasseAux.case_41 N hw
  · exact absurd hpr (by norm_num)
  · exact HasseAux.case_43 N hw
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact HasseAux.case_47 N hw
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact HasseAux.case_53 N hw
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact HasseAux.case_59 N hw
  · exact absurd hpr (by norm_num)
  · exact HasseAux.case_61 N hw
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact HasseAux.case_67 N hw
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact HasseAux.case_71 N hw
  · exact absurd hpr (by norm_num)
  · exact HasseAux.case_73 N hw
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact HasseAux.case_79 N hw
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact HasseAux.case_83 N hw
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact HasseAux.case_89 N hw
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact HasseAux.case_97 N hw
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
