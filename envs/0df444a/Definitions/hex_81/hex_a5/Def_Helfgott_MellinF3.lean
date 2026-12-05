-- Prove2me | Definitions.hex_81.hex_a5.Def_Helfgott_MellinF3
-- name    : Helfgott_MellinF3
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-05T13:07:43.749191+00:00
-- url     : https://prove2.me/theorems/81a5bb6b-e4ac-5741-9116-ca3e20b1205c
-- title:
--   Mellin core MellinF3
-- statement:
--   External Lean formalization core, split part.
-- source:
--   calr3/ternary-goldbach, split for compile budget

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_09.hex_6f.Def_Helfgott_MellinF1
import Definitions.hex_d1.hex_23.Def_Helfgott_MellinF2

/- ===== TernaryGoldbach/MinorArcs/Montgomery.lean ===== -/

/-!
# Ramanujan sums and Montgomery's inequality

* `ramanujan_coprime`: `∑_{a mod q, (a,q)=1} e(an/q) = μ(q)` for `(n, q) = 1`.
* `montgomery_ineq`: for squarefree `r` and `a(n)` supported on `n` coprime to `r`,
  `|S(α)|² ≤ φ(r) ∑_{b mod r, (b,r)=1} |S(α + b/r)|²`, where `S(β) = ∑ a(n) e(βn)`.
  This is Montgomery's inequality [Mon68], [IK04, Lemma 7.15] in the case `ω(p) = 1` used by
  [H, (5.40), (5.46)]; in this case it is just Cauchy–Schwarz plus the Ramanujan sum.
-/

open Finset Complex
open ArithmeticFunction (moebius)

namespace TernaryGoldbach

theorem e_eq_one_iff (t : ℝ) : e t = 1 ↔ ∃ n : ℤ, t = n := by
  rw [e, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    have : ((t : ℂ) - n) * (2 * Real.pi * I) = 0 := by rw [sub_mul, ← hn]; ring
    have := (mul_eq_zero.1 this).resolve_right hpi
    exact_mod_cast sub_eq_zero.1 this
  · rintro ⟨n, rfl⟩; exact ⟨n, by push_cast; ring⟩

theorem e_nat_mul' (b : ℕ) (t : ℝ) : e (b * t) = e t ^ b := by
  rw [e, e, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- `∑_{b < m} e(bn/m) = m` if `m ∣ n`, `0` otherwise. -/
theorem sum_e_range (m n : ℕ) (hm : 1 ≤ m) :
    ∑ b ∈ range m, e (b * n / m) = if m ∣ n then (m : ℂ) else 0 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hterm : ∀ b : ℕ, e (b * n / m) = e (n / m) ^ b := fun b => by
    rw [← e_nat_mul']; congr 1; ring
  simp_rw [hterm]
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have : e ((m : ℝ) * k / m) = 1 := (e_eq_one_iff _).2 ⟨k, by push_cast; field_simp⟩
    push_cast
    simp [this]
  · have hne : e (n / m) ≠ 1 := by
      intro h
      obtain ⟨k, hk⟩ := (e_eq_one_iff _).1 h
      apply hdvd
      have : (n : ℝ) = m * k := by field_simp at hk; linarith
      have hk0 : (0 : ℤ) ≤ k := by
        by_contra hneg; push Not at hneg
        have : (k : ℝ) < 0 := by exact_mod_cast hneg
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith [show (0 : ℝ) < m by positivity]
      have hz : (n : ℤ) = m * k := by exact_mod_cast this
      refine ⟨k.toNat, ?_⟩
      have : ((n : ℕ) : ℤ) = ((m * k.toNat : ℕ) : ℤ) := by
        push_cast; rw [Int.toNat_of_nonneg hk0]; exact hz
      exact_mod_cast this
    rw [geom_sum_eq hne]
    have : e (n / m) ^ m = 1 := by
      rw [← e_nat_mul', (e_eq_one_iff _).2 ⟨n, by push_cast; field_simp⟩]
    rw [this]; simp

theorem sum_moebius_divisors (g : ℕ) (_hg : 1 ≤ g) :
    ∑ d ∈ g.divisors, (moebius d : ℂ) = if g = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f g)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← h]
  simp [ArithmeticFunction.intCoe_apply]

/-- **Ramanujan sum at `n` coprime to `q`**: `∑_{a < q, (a,q)=1} e(an/q) = μ(q)`. -/
theorem ramanujan_coprime (q n : ℕ) (hq : 1 ≤ q) (hn : Nat.Coprime n q) :
    ∑ a ∈ (range q).filter q.Coprime, e (a * n / q) = moebius q := by
  rw [sum_filter]
  -- Möbius inversion of the coprimality condition.
  have h1 : ∀ a ∈ range q, (if q.Coprime a then e (a * n / q) else 0) =
      ∑ d ∈ q.divisors, if d ∣ a then (moebius d : ℂ) * e (a * n / q) else 0 := by
    intro a _
    have hg : 1 ≤ Nat.gcd q a := Nat.gcd_pos_of_pos_left _ (by omega)
    have := sum_moebius_divisors (Nat.gcd q a) hg
    rw [← sum_filter]
    have hfilt : q.divisors.filter (· ∣ a) = (Nat.gcd q a).divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h1, h2⟩, by omega⟩
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h1, by omega⟩, h2⟩
    rw [hfilt, ← sum_mul, this]
    simp only [Nat.Coprime]
    split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm]
  -- The inner sums.
  have h2 : ∀ d ∈ q.divisors, (∑ a ∈ range q, if d ∣ a then (moebius d : ℂ) * e (a * n / q) else 0) =
      if d = q then (moebius q : ℂ) else 0 := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨m, hm⟩, _⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega)
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega)
    rw [← sum_filter, ← mul_sum]
    have himg : (range q).filter (d ∣ ·) = (range m).map ⟨(d * ·), mul_right_injective₀ hd0.ne'⟩ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨ha, ⟨b, rfl⟩⟩
        exact ⟨b, by rw [hm] at ha; exact (Nat.mul_lt_mul_left hd0).1 ha, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨by rw [hm]; exact (Nat.mul_lt_mul_left hd0).2 hb, dvd_mul_right _ _⟩
    rw [himg, sum_map]
    have h3 : ∀ b ∈ range m, e (((d * b : ℕ) : ℝ) * n / q) = e (b * n / m) := by
      intro b _
      congr 1; rw [hm]; push_cast
      have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      field_simp
    simp only [Function.Embedding.coeFn_mk]
    rw [sum_congr rfl h3, sum_e_range m n hm1]
    by_cases hmn : m ∣ n
    · have hm1' : m = 1 := by
        have : m ∣ Nat.gcd n q := Nat.dvd_gcd hmn ⟨d, by rw [hm]; ring⟩
        rw [hn] at this; exact Nat.dvd_one.1 this
      have hdq : d = q := by rw [hm, hm1', mul_one]
      rw [if_pos hmn, if_pos hdq, hm1', hdq]; simp
    · rw [if_neg hmn, mul_zero, if_neg]
      rintro rfl
      apply hmn
      have : m = 1 := by
        have : d * m = d * 1 := by rw [← hm, mul_one]
        exact Nat.eq_of_mul_eq_mul_left hd0 this
      rw [this]; exact one_dvd _
  rw [sum_congr rfl h2, sum_ite_eq']
  simp [Nat.mem_divisors, show q ≠ 0 by omega]

/-- **Montgomery's inequality** (case `ω(p) = 1`): for squarefree `r` and `a(n)` supported on
`n` coprime to `r`, `|S(α)|² ≤ φ(r) ∑_{b < r, (b,r)=1} |S(α + b/r)|²`. -/
theorem montgomery_ineq {r : ℕ} (hr : Squarefree r) (s : Finset ℕ) (a : ℕ → ℂ)
    (hs : ∀ n ∈ s, Nat.Coprime n r) (α : ℝ) :
    ‖∑ n ∈ s, a n * e (α * n)‖ ^ 2 ≤
      (Nat.totient r : ℝ) * ∑ b ∈ (range r).filter r.Coprime,
        ‖∑ n ∈ s, a n * e ((α + b / r) * n)‖ ^ 2 := by
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (by rintro rfl; exact not_squarefree_zero hr)
  set T := (range r).filter r.Coprime
  have hsum : ∑ b ∈ T, ∑ n ∈ s, a n * e ((α + b / r) * n) =
      (moebius r : ℂ) * ∑ n ∈ s, a n * e (α * n) := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have : ∀ b ∈ T, a n * e ((α + b / r) * n) = a n * e (α * n) * e (b * n / r) := by
      intro b _; rw [mul_assoc, ← e_add]; congr 2; ring
    rw [sum_congr rfl this, ← mul_sum, ramanujan_coprime r n hr1 (hs n hn)]
    ring
  have hμ : ‖(moebius r : ℂ)‖ = 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hr
  have h1 : ‖∑ n ∈ s, a n * e (α * n)‖ ≤ ∑ b ∈ T, ‖∑ n ∈ s, a n * e ((α + b / r) * n)‖ := by
    have := norm_sum_le T (fun b => ∑ n ∈ s, a n * e ((α + b / r) * n))
    rw [hsum, norm_mul, hμ, one_mul] at this; exact this
  have h2 := sq_sum_le_card_mul_sum_sq (s := T) (f := fun b => ‖∑ n ∈ s, a n * e ((α + b / r) * n)‖)
  have hcard : (#T : ℝ) = Nat.totient r := by rw [Nat.totient_eq_card_coprime]
  rw [hcard] at h2
  calc ‖∑ n ∈ s, a n * e (α * n)‖ ^ 2 ≤ (∑ b ∈ T, ‖∑ n ∈ s, a n * e ((α + b / r) * n)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

end TernaryGoldbach


/- ===== TernaryGoldbach/Prelim/GaussInduced.lean ===== -/

/-!
# Gauss sums of induced characters

For `f : ℕ → ℂ` periodic mod `N`, completely multiplicative, vanishing on `b` not coprime to `N`
(a Dirichlet character mod `N`, read on `ℕ`), and `r ≥ 1`:

`Σ_{b < Nr, (b, Nr) = 1} f(b) e(b/Nr) = μ(r) f(r) Σ_{c < N} f(c) e(c/N)`   (`gauss_induced`).

So the Gauss sum of the character mod `Nr` induced by `f` is `μ(r) f(r) τ(f)`; in particular it
vanishes unless `r` is squarefree and coprime to `N`.  (Montgomery–Vaughan, Thm. 9.10; no
primitivity is needed here.)  Used for [H, Prop. 12.1.1] via [Bom74, Thm. 7A].

Proved, with no `sorry`.
-/

open Finset

namespace TernaryGoldbach

/-- `Σ_{c < Nt} g(c) = Σ_{c₀ < N} Σ_{j < t} g(c₀ + Nj)`. -/
theorem sum_range_mul_split {M : Type*} [AddCommMonoid M] (g : ℕ → M) (N t : ℕ) :
    ∑ c ∈ range (N * t), g c = ∑ c₀ ∈ range N, ∑ j ∈ range t, g (c₀ + N * j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show N * (t + 1) = N * t + N by ring, sum_range_add, ih]
    simp only [sum_range_succ, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun c _ => ?_
    rw [add_comm]

/-- The inner sum: `Σ_{c < Nt} f(c) e(c/Nt) = [t = 1] Σ_{c < N} f(c) e(c/N)` for `f` periodic
mod `N`. -/
theorem sum_periodic_e {N t : ℕ} (hN : 1 ≤ N) (ht : 1 ≤ t) (f : ℕ → ℂ)
    (hper : ∀ b, f (b + N) = f b) :
    ∑ c ∈ range (N * t), f c * e (c / (N * t)) =
      if t = 1 then ∑ c ∈ range N, f c * e (c / N) else 0 := by
  have hperk : ∀ b j, f (b + N * j) = f b := by
    intro b j
    induction j with
    | zero => simp
    | succ j ih => rw [show b + N * (j + 1) = (b + N * j) + N by ring, hper, ih]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  rw [sum_range_mul_split]
  have h1 : ∀ c₀ ∈ range N, ∑ j ∈ range t, f (c₀ + N * j) * e (((c₀ + N * j : ℕ) : ℝ) / (N * t)) =
      f c₀ * e (c₀ / (N * t)) * ∑ j ∈ range t, e (j * 1 / t) := by
    intro c₀ _
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [hperk, mul_assoc, ← e_add]
    congr 2
    push_cast
    field_simp
  rw [sum_congr rfl h1]
  have h2 := sum_e_range t 1 ht
  simp only [Nat.cast_one] at h2
  rw [← sum_mul, h2]
  by_cases ht1 : t = 1
  · subst ht1; simp
  · rw [if_neg (by rwa [Nat.dvd_one]), if_neg ht1, mul_zero]

/-- **Gauss sum of an induced character**: for `f` periodic mod `N`, completely multiplicative,
and zero off the residues coprime to `N`,
`Σ_{b < Nr, (b, Nr) = 1} f(b) e(b/Nr) = μ(r) f(r) Σ_{c < N} f(c) e(c/N)`. -/
theorem gauss_induced {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (f : ℕ → ℂ)
    (hper : ∀ b, f (b + N) = f b) (hmul : ∀ a b, f (a * b) = f a * f b)
    (hzero : ∀ b, ¬ Nat.Coprime b N → f b = 0) :
    ∑ b ∈ (range (N * r)).filter (fun b => Nat.Coprime b (N * r)), f b * e (b / (N * r)) =
      moebius r * f r * ∑ c ∈ range N, f c * e (c / N) := by
  rw [sum_filter]
  -- `[b coprime to Nr] f(b) = Σ_{d ∣ r, d ∣ b} μ(d) f(b)`
  have h1 : ∀ b ∈ range (N * r), (if Nat.Coprime b (N * r) then f b * e (b / (N * r)) else 0) =
      ∑ d ∈ r.divisors, if d ∣ b then (moebius d : ℂ) * (f b * e (b / (N * r))) else 0 := by
    intro b _
    have hg : 1 ≤ Nat.gcd r b := Nat.gcd_pos_of_pos_left _ (by omega)
    have hm := sum_moebius_divisors (Nat.gcd r b) hg
    rw [← sum_filter]
    have hfilt : r.divisors.filter (· ∣ b) = (Nat.gcd r b).divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h1, h2⟩, by omega⟩
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h1, by omega⟩, h2⟩
    rw [hfilt, ← sum_mul, hm]
    by_cases hbN : Nat.Coprime b N
    · by_cases hbr : Nat.gcd r b = 1
      · rw [if_pos hbr, if_pos (Nat.Coprime.mul_right hbN (Nat.coprime_comm.1 hbr)), one_mul]
      · rw [if_neg hbr, zero_mul, if_neg]
        intro h
        exact hbr (Nat.coprime_comm.1 (Nat.Coprime.coprime_mul_left_right h))
    · rw [hzero b hbN, zero_mul]; split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm]
  -- the inner sums
  have h2 : ∀ d ∈ r.divisors, (∑ b ∈ range (N * r),
      if d ∣ b then (moebius d : ℂ) * (f b * e (b / (N * r))) else 0) =
      if d = r then (moebius r : ℂ) * f r * ∑ c ∈ range N, f c * e (c / N) else 0 := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨t, ht⟩, _⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at ht; omega)
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero (by rintro rfl; simp at ht; omega)
    rw [← sum_filter, ← mul_sum]
    have himg : (range (N * r)).filter (d ∣ ·) =
        (range (N * t)).map ⟨(d * ·), mul_right_injective₀ hd0.ne'⟩ := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hb, ⟨c, rfl⟩⟩
        refine ⟨c, ?_, rfl⟩
        rw [ht, show N * (d * t) = d * (N * t) by ring] at hb
        exact (Nat.mul_lt_mul_left hd0).1 hb
      · rintro ⟨c, hc, rfl⟩
        refine ⟨?_, dvd_mul_right _ _⟩
        rw [ht, show N * (d * t) = d * (N * t) by ring]
        exact (Nat.mul_lt_mul_left hd0).2 hc
    rw [himg, sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have h3 : ∀ c ∈ range (N * t), f (d * c) * e (((d * c : ℕ) : ℝ) / (N * r)) =
        f d * (f c * e (c / (N * t))) := by
      intro c _
      rw [hmul, mul_assoc]
      congr 3
      rw [ht]; push_cast
      have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      field_simp
    rw [sum_congr rfl h3, ← mul_sum]
    have h4 := sum_periodic_e hN ht1 f hper
    rw [h4]
    by_cases htt : t = 1
    · have hdr : d = r := by rw [ht, htt, mul_one]
      subst hdr
      rw [if_pos htt, if_pos rfl]; ring
    · rw [if_neg htt, mul_zero, mul_zero, if_neg]
      intro hdr
      apply htt
      have : d * t = d * 1 := by rw [← ht, hdr, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hd0 this
  rw [sum_congr rfl h2, sum_ite_eq']
  simp [Nat.mem_divisors, show r ≠ 0 by omega]

/-! ## Primitive characters: `|τ(χ)|² = N` -/

/-- Sums over `ZMod N` as sums over `0 ≤ c < N`. -/
theorem sum_zmod_eq_sum_range {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M] (F : ZMod N → M) :
    ∑ x : ZMod N, F x = ∑ c ∈ range N, F (c : ZMod N) := by
  refine Finset.sum_nbij' (fun x : ZMod N => x.val) (fun c : ℕ => (c : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
  · intro c _; exact Finset.mem_univ _
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro c hc; exact ZMod.val_cast_of_lt (Finset.mem_range.1 hc)
  · intro x _; rw [ZMod.natCast_zmod_val]

/-- `stdAddChar (c mod N) = e(c/N)`. -/
theorem stdAddChar_natCast_eq_e {N : ℕ} [NeZero N] (c : ℕ) :
    (ZMod.stdAddChar (c : ZMod N) : ℂ) = e (c / N) := by
  have h := ZMod.stdAddChar_coe (N := N) (c : ℤ)
  simp only [Int.cast_natCast] at h
  rw [h, e]
  congr 1
  push_cast
  ring

/-- The Gauss sum `τ(χ) = Σ_{c < N} χ(c) e(c/N)` (Mathlib's `gaussSum` with `stdAddChar`). -/
theorem gaussSum_eq_sum_range {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    gaussSum χ ZMod.stdAddChar = ∑ c ∈ range N, χ (c : ZMod N) * e (c / N) := by
  rw [gaussSum, sum_zmod_eq_sum_range]
  refine sum_congr rfl fun c _ => ?_
  rw [stdAddChar_natCast_eq_e]

/-- **`|τ(χ)|² = N` for primitive `χ` mod `N`.** -/
theorem norm_sq_gaussSum_of_isPrimitive {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = N := by
  classical
  set ψ : AddChar (ZMod N) ℂ := ZMod.stdAddChar
  set τ := gaussSum χ ψ
  have hψ : ψ.IsPrimitive := ZMod.isPrimitive_stdAddChar N
  have hconj : ∀ x : ZMod N, (starRingEnd ℂ) (ψ x) = ψ (-x) := by
    intro x
    rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (by
      have hp : ((ZMod.toCircle x : Circle) : ℂ) ∈ Metric.sphere (0 : ℂ) 1 :=
        (ZMod.toCircle x).property
      rw [mem_sphere_zero_iff_norm] at hp
      simpa [ψ, ZMod.stdAddChar_apply] using hp)]
  set K : ℝ := ∑ a : ZMod N, ‖χ a‖ ^ 2
  have hK : 0 < K := by
    have : ‖χ 1‖ ^ 2 ≤ K :=
      Finset.single_le_sum (f := fun a => ‖χ a‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ _)
    rw [map_one, norm_one] at this
    linarith
  -- first evaluation
  have hA1 : ∑ a : ZMod N, ‖gaussSum χ (ψ.mulShift a)‖ ^ 2 = K * ‖τ‖ ^ 2 := by
    simp_rw [gaussSum_mulShift_of_isPrimitive ψ hχ, norm_mul, mul_pow, ← Finset.sum_mul]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [← MulChar.star_apply', norm_star]
  -- second evaluation
  have hA2 : ∑ a : ZMod N, ‖gaussSum χ (ψ.mulShift a)‖ ^ 2 = N * K := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [← Complex.mul_conj', gaussSum, map_sum, map_mul, AddChar.mulShift_apply, hconj,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ b : ZMod N, ∑ a : ZMod N, ∑ b' : ZMod N,
        χ b * ψ (a * b) * ((starRingEnd ℂ) (χ b') * ψ (-(a * b'))) =
        (N : ℂ) * (χ b * (starRingEnd ℂ) (χ b)) := by
      intro b
      rw [Finset.sum_comm]
      have h2 : ∀ b' : ZMod N, ∑ a : ZMod N,
          χ b * ψ (a * b) * ((starRingEnd ℂ) (χ b') * ψ (-(a * b'))) =
          χ b * (starRingEnd ℂ) (χ b') * ∑ a : ZMod N, ψ (a * (b - b')) := by
        intro b'
        rw [Finset.mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [show a * (b - b') = a * b + -(a * b') by ring, AddChar.map_add_eq_mul]
        ring
      simp_rw [h2, AddChar.sum_mulShift _ hψ, sub_eq_zero, ZMod.card]
      simp [Finset.sum_ite_eq]
      ring
    rw [Finset.sum_congr rfl fun b _ => this b, ← Finset.mul_sum]
    congr 1
    simp only [K]
    push_cast
    exact Finset.sum_congr rfl fun (b : ZMod N) _ => Complex.mul_conj' _
  have := hA1.symm.trans hA2
  have hK' : K ≠ 0 := hK.ne'
  field_simp at this
  linarith

end TernaryGoldbach


/- ===== TernaryGoldbach/Explicit/LGrowth.lean ===== -/

/-!
# Growth of `L(s, χ)` in `ℜs > 0` (`χ ≠ 1`)

`L(s, χ) = s ∫₁^∞ S(t) t^{-s-1} dt` for `ℜs > 0`, where `S(t) = Σ_{1 ≤ k ≤ t} χ(k)` (by the identity
theorem from `ℜs > 1`, where it is Abel summation), and `|S(t)| ≤ q + 1`. Hence
`|L(s, χ)| ≤ (q + 1)|s|/ℜs`.
-/

open Complex MeasureTheory Set Filter
open Finset (range Icc)

namespace TernaryGoldbach.Explicit

variable {q : ℕ} [NeZero q]

theorem sum_range_shift_eq_zero {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (m : ℕ) :
    ∑ k ∈ range q, χ ((m + k : ℕ) : ZMod q) = 0 := by
  induction m with
  | zero =>
    simp only [zero_add]
    rw [← TernaryGoldbach.sum_zmod_eq_sum_range]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  | succ m ih =>
    have h1 := Finset.sum_range_succ (fun k => χ ((m + k : ℕ) : ZMod q)) q
    have h2 := Finset.sum_range_succ' (fun k => χ ((m + k : ℕ) : ZMod q)) q
    have hper : ((m + q : ℕ) : ZMod q) = ((m + 0 : ℕ) : ZMod q) := by
      push_cast; simp
    rw [ih, zero_add, hper] at h1
    have e : ∀ k, ((m + (k + 1) : ℕ) : ZMod q) = ((m + 1 + k : ℕ) : ZMod q) := fun k => by
      congr 1; ring
    simp only [e] at h2
    rw [h1] at h2
    linear_combination -h2

theorem sum_range_mul_eq_zero {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (a : ℕ) :
    ∑ k ∈ range (q * a), χ (k : ZMod q) = 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show q * (a + 1) = q * a + q by ring, Finset.sum_range_add, ih, zero_add]
    exact sum_range_shift_eq_zero hχ (q * a)

theorem norm_sum_range_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ range n, χ (k : ZMod q)‖ ≤ q := by
  conv_lhs => rw [← Nat.div_add_mod n q]
  rw [Finset.sum_range_add, sum_range_mul_eq_zero hχ, zero_add]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ range (n % q), ‖χ ((q * (n / q) + i : ℕ) : ZMod q)‖
      ≤ ∑ i ∈ range (n % q), (1 : ℝ) := Finset.sum_le_sum fun i _ => DirichletCharacter.norm_le_one _ _
    _ = (n % q : ℕ) := by simp
    _ ≤ q := by exact_mod_cast (Nat.mod_lt n (Nat.pos_of_ne_zero (NeZero.ne q))).le

/-- The partial sums `S(n) = Σ_{1 ≤ k ≤ n} χ(k)`. -/
noncomputable def psum (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ := ∑ k ∈ Icc 1 n, χ (k : ZMod q)

theorem norm_psum_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (n : ℕ) : ‖psum χ n‖ ≤ q + 1 := by
  have h : ∑ k ∈ range (n + 1), χ (k : ZMod q) = χ (0 : ℕ) + psum χ n := by
    rw [Finset.sum_range_succ', add_comm, psum]
    congr 1
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k : ℕ => χ (k : ZMod q)), zero_add,
      Finset.Ico_add_one_right_eq_Icc]
  have h2 : psum χ n = ∑ k ∈ range (n + 1), χ (k : ZMod q) - χ (0 : ℕ) := by rw [h]; ring
  rw [h2]
  refine (norm_sub_le _ _).trans (add_le_add (norm_sum_range_le hχ _) ?_)
  exact DirichletCharacter.norm_le_one _ _

omit [NeZero q] in
theorem measurable_psum_floor (χ : DirichletCharacter ℂ q) :
    Measurable fun t : ℝ => psum χ ⌊t⌋₊ :=
  (measurable_from_nat (f := psum χ)).comp Nat.measurable_floor

/-! ## `L(s, χ) = s ∫₁^∞ S(t) t^{-s-1} dt` for `ℜs > 0` -/

/-- `∫₁^∞ S(t) t^{-s-1} dt`. -/
noncomputable def Iint (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∫ t in Ioi (1:ℝ), psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))

theorem norm_cpow_neg {t : ℝ} (ht : 0 < t) (s : ℂ) :
    ‖(t : ℂ) ^ (-(s + 1))‖ = t ^ (-(s.re + 1)) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp

omit [NeZero q] in
theorem aesm_integrand (χ : DirichletCharacter ℂ q) (s : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Ioi 1)) := by
  refine (measurable_psum_floor χ).aestronglyMeasurable.mul ?_
  refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
  exact (Complex.continuousAt_ofReal_cpow_const t _
    (Or.inr (by have : (1:ℝ) < t := ht; positivity))).continuousWithinAt

theorem integrableOn_integrand {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  refine ((integrableOn_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith) one_pos).const_mul
    ((q : ℝ) + 1)).mono' (aesm_integrand χ s) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
  have ht' : (0:ℝ) < t := lt_trans one_pos ht
  rw [norm_mul, norm_cpow_neg ht']
  exact mul_le_mul_of_nonneg_right (norm_psum_le hχ _) (Real.rpow_nonneg ht'.le _)

theorem hasDerivAt_Iint {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s₀ : ℂ} (hs : 0 < s₀.re) :
    HasDerivAt (Iint χ) (∫ t in Ioi (1:ℝ), psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s₀ + 1)) *
      (-(Real.log t : ℂ))) s₀ := by
  set σ₀ := s₀.re
  have hball : ∀ s ∈ Metric.ball s₀ (σ₀ / 2), σ₀ / 2 < s.re := fun s hs' => by
    rw [Metric.mem_ball, dist_eq_norm] at hs'
    have := Complex.abs_re_le_norm (s - s₀)
    rw [Complex.sub_re] at this
    linarith [neg_abs_le (s.re - s₀.re)]
  have hbd : IntegrableOn (fun t : ℝ => ((q : ℝ) + 1) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 1))
    (F := fun s t => psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)))
    (F' := fun s t => psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)) * (-(Real.log t : ℂ))) (x₀ := s₀)
    (bound := fun t => ((q : ℝ) + 1) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1))
    (Metric.ball_mem_nhds s₀ (half_pos hs))
    (Filter.Eventually.of_forall fun s => aesm_integrand χ s)
    (integrableOn_integrand hχ hs)
    ((aesm_integrand χ s₀).mul
      (Complex.measurable_ofReal.comp Real.measurable_log).neg.aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht s hs' => by
      have ht' : (1:ℝ) < t := ht
      have ht0 : (0:ℝ) < t := by linarith
      have hσ := hball s hs'
      rw [norm_mul, norm_mul, norm_cpow_neg ht0, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg ht'.le)]
      have hlog : Real.log t ≤ t ^ (σ₀ / 4) / (σ₀ / 4) := Real.log_le_rpow_div ht0.le (by positivity)
      have hpow : t ^ (-(s.re + 1)) ≤ t ^ (-(σ₀ / 2) - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht'.le (by linarith)
      have e : t ^ (-(σ₀ / 2) - 1) * (t ^ (σ₀ / 4) / (σ₀ / 4)) = (4 / σ₀) * t ^ (-(σ₀ / 4) - 1) := by
        rw [mul_div_assoc', ← Real.rpow_add ht0, show -(σ₀ / 2) - 1 + σ₀ / 4 = -(σ₀ / 4) - 1 by ring]
        field_simp
      calc ‖psum χ ⌊t⌋₊‖ * t ^ (-(s.re + 1)) * Real.log t
          ≤ ((q : ℝ) + 1) * t ^ (-(σ₀ / 2) - 1) * (t ^ (σ₀ / 4) / (σ₀ / 4)) :=
            mul_le_mul (mul_le_mul (norm_psum_le hχ _) hpow (Real.rpow_nonneg ht0.le _)
              (by positivity)) hlog (Real.log_nonneg ht'.le) (by positivity)
          _ = ((q : ℝ) + 1) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1) := by rw [mul_assoc, e]; ring))
    hbd
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht s _ => by
      have ht0 : (0:ℝ) < t := lt_trans one_pos ht
      have ht0' : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      have h1 : HasDerivAt (fun s : ℂ => -(s + 1)) (-1) s := ((hasDerivAt_id s).add_const 1).neg
      refine ((h1.const_cpow (Or.inl ht0')).const_mul (psum χ ⌊t⌋₊)).congr_deriv ?_
      rw [← Complex.ofReal_log ht0.le]; ring))
  exact h.2

theorem differentiableOn_mul_Iint {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (fun s => s * Iint χ s) {s : ℂ | 0 < s.re} := fun _s hs =>
  (differentiableAt_id.mul (hasDerivAt_Iint hχ hs).differentiableAt).differentiableWithinAt

theorem LFunction_eq_mul_Iint {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s = s * Iint χ s := by
  set U := {s : ℂ | 0 < s.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ χ.LFunction U := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hg : AnalyticOnNhd ℂ (fun s => s * Iint χ s) U :=
    (differentiableOn_mul_Iint hχ).analyticOnNhd hUo
  have h2 : (2 : ℂ) ∈ U := by show (0:ℝ) < (2:ℂ).re; norm_num
  have hev : χ.LFunction =ᶠ[nhds (2 : ℂ)] fun s => s * Iint χ s := by
    have hopen : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show (1:ℝ) < (2:ℂ).re; norm_num)
    filter_upwards [hopen] with s hs1
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
    have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, χ (k : ZMod q)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (0 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound ((q : ℝ) + 1) (Filter.Eventually.of_forall fun n => ?_)
      simp only [Real.rpow_zero, norm_one, mul_one]
      exact norm_psum_le hχ n
    exact LSeries_eq_mul_integral _ le_rfl (by linarith) (χ.LSeriesSummable_of_one_lt_re hs1) hO
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hUc h2 hev hs

/-- **`|L(s, χ)| ≤ (q + 1)|s|/ℜs`** for `ℜs > 0`, `χ ≠ 1`. -/
theorem norm_LFunction_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤ ((q : ℝ) + 1) * ‖s‖ / s.re := by
  rw [LFunction_eq_mul_Iint hχ hs, norm_mul, Iint]
  have hb : ‖∫ t in Ioi (1:ℝ), psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))‖ ≤ ((q : ℝ) + 1) / s.re := by
    have hi := (integrableOn_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith) one_pos).const_mul
      ((q : ℝ) + 1)
    refine (MeasureTheory.norm_integral_le_of_norm_le hi ((ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun t ht => ?_))).trans (le_of_eq ?_)
    · have ht' : (0:ℝ) < t := lt_trans one_pos ht
      rw [norm_mul, norm_cpow_neg ht']
      exact mul_le_mul_of_nonneg_right (norm_psum_le hχ _) (Real.rpow_nonneg ht'.le _)
    · rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow]
      have : s.re ≠ 0 := hs.ne'
      field_simp
      ring_nf
      field_simp
  calc ‖s‖ * ‖∫ t in Ioi (1:ℝ), psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))‖
      ≤ ‖s‖ * (((q : ℝ) + 1) / s.re) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = _ := by ring

end TernaryGoldbach.Explicit


