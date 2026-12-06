-- Prove2me | solution 1 for PvsNP.prime_power_cartier_section_preserves_linear_degree_cap
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T21:06:32.381704+00:00
-- url     : https://prove2.me/submissions/05b72f3e-d17b-402c-a314-6e7da864934f

import Mathlib

set_option autoImplicit false

open MvPowerSeries

set_option autoImplicit false

namespace PvsNP.CartierLinearSweep

open MvPowerSeries

variable {σ R : Type*} [CommRing R]

/-- Select a vector residue class of exponent coordinates, then divide the
selected exponent offsets by the common radix. -/
noncomputable def cartier (q : ℕ) (d : σ →₀ ℕ) (P : MvPowerSeries σ R) :
    MvPowerSeries σ R :=
  fun k => coeff (q • k + d) P

@[simp] theorem coeff_cartier (q : ℕ) (d k : σ →₀ ℕ) (P : MvPowerSeries σ R) :
    coeff k (cartier q d P) = coeff (q • k + d) P := rfl

/-- Simultaneous residue extraction commutes with a second factor whose
exponents are all stretched by the radix. -/
theorem cartier_expand_mul (q : ℕ) (hq : q ≠ 0) (d : σ →₀ ℕ) (bounded : ∀ i, d i < q)
    (F G : MvPowerSeries σ R) :
    cartier q d (F * expand q hq G) = cartier q d F * G := by
  classical
  ext k
  rw [coeff_cartier, coeff_mul, coeff_mul]
  let emb : ((σ →₀ ℕ) × (σ →₀ ℕ)) ↪ ((σ →₀ ℕ) × (σ →₀ ℕ)) :=
    ⟨fun x => (q • x.1 + d, q • x.2), by
      rintro ⟨a, b⟩ ⟨a', b'⟩ eq
      apply Prod.ext
      · exact (nsmul_right_inj hq).mp (add_right_cancel (congrArg Prod.fst eq))
      · exact (nsmul_right_inj hq).mp (congrArg Prod.snd eq)⟩
  let small := Finset.HasAntidiagonal.antidiagonal k
  let large := Finset.HasAntidiagonal.antidiagonal (q • k + d)
  let g := fun x : (σ →₀ ℕ) × (σ →₀ ℕ) =>
    coeff x.1 F * coeff x.2 (expand q hq G)
  change (∑ x ∈ large, g x) =
    ∑ x ∈ small, coeff x.1 (cartier q d F) * coeff x.2 G
  have included : small.map emb ⊆ large := by
    intro x hx
    obtain ⟨⟨a, b⟩, hsum, rfl⟩ := Finset.mem_map.mp hx
    have h : a + b = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hsum
    apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
    change q • a + d + q • b = q • k + d
    rw [← h, nsmul_add]
    ac_rfl
  have onlyMapped (x : (σ →₀ ℕ) × (σ →₀ ℕ)) (hx : x ∈ large) (notMap : x ∉ small.map emb) :
      g x = 0 := by
    by_cases divisible : ∀ i, q ∣ x.2 i
    · exfalso
      let j : σ →₀ ℕ := x.2.mapRange (fun z => z / q) (Nat.zero_div q)
      have xj : q • j = x.2 := by
        ext i
        simp only [j, Finsupp.nsmul_apply, nsmul_eq_mul, Finsupp.mapRange_apply]
        exact Nat.mul_div_cancel' (divisible i)
      have eq : x.1 + x.2 = q • k + d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have less : j ≤ k := by
        intro i
        by_contra! bad
        have scale : q * (k i + 1) ≤ q * j i := Nat.mul_le_mul_left q bad
        have sum := congrArg (fun s : σ →₀ ℕ => s i) eq
        have scaled := congrArg (fun s : σ →₀ ℕ => s i) xj
        simp only [Finsupp.add_apply, Finsupp.nsmul_apply, nsmul_eq_mul, Nat.cast_id] at sum scaled
        rw [Nat.mul_add, Nat.mul_one] at scale
        have smallDigit := bounded i
        omega
      apply notMap
      refine Finset.mem_map.mpr ⟨(k-j, j), Finset.HasAntidiagonal.mem_antidiagonal.mpr (tsub_add_cancel_of_le less), ?_⟩
      apply Prod.ext
      · change q • (k-j) + d = x.1
        apply add_right_cancel (b := x.2)
        rw [eq, ← xj]
        calc
          q • (k-j) + d + q • j = q • ((k-j) + j) + d := by rw [nsmul_add]; ac_rfl
          _ = q • k + d := by rw [tsub_add_cancel_of_le less]
      · exact xj
    · push Not at divisible
      obtain ⟨i, hd⟩ := divisible
      simp [g, coeff_expand_of_not_dvd _ _ _ hd]
  rw [← Finset.sum_subset included onlyMapped, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x _
  change coeff (q • x.1 + d) F * coeff (q • x.2) (expand q hq G) = _
  rw [coeff_expand_smul, coeff_cartier]

/-- A denominator fixed by radix Frobenius stays fixed after taking a
residue of a quotient. Only its numerator changes. -/
theorem cartier_quotient_step (q : ℕ) (hq : q ≠ 0) (d : σ →₀ ℕ) (bounded : ∀ i, d i < q)
    (P Q I : MvPowerSeries σ R) (inverse : Q * I = 1)
    (frobenius : expand q hq Q = Q ^ q) :
    cartier q d (P * I) = cartier q d (P * Q ^ (q - 1)) * I := by
  have expandedInverse : Q ^ q * expand q hq I = 1 := by
    rw [← frobenius, ← map_mul, inverse, map_one]
  have prevPow : Q ^ (q - 1) * Q = Q ^ q := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
  have liftNumerator : P * I = (P * Q ^ (q - 1)) * expand q hq I := by
    calc
      P * I = ((P * Q ^ (q - 1)) * expand q hq I) * (Q * I) := by
        rw [show ((P * Q ^ (q - 1)) * expand q hq I) * (Q * I) =
          (P * ((Q ^ (q - 1) * Q) * expand q hq I)) * I by ac_rfl,
          prevPow, expandedInverse, mul_one]
      _ = _ := by rw [inverse, mul_one]
  rw [liftNumerator, cartier_expand_mul q hq d bounded]


/-- Coordinatewise support bound on a numerator or denominator. -/
def Fits (cap : σ → ℕ) (P : MvPowerSeries σ R) : Prop :=
  ∀ k i, cap i < k i → coeff k P = 0

theorem fits_mul {a b : σ → ℕ} {F G : MvPowerSeries σ R} (hF : Fits a F) (hG : Fits b G) :
    Fits (fun i => a i + b i) (F * G) := by
  classical
  intro n i overflow
  change a i + b i < n i at overflow
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro z hz
  have total := congrArg (fun e : σ →₀ ℕ => e i) (Finset.HasAntidiagonal.mem_antidiagonal.mp hz)
  simp only [Finsupp.add_apply] at total
  by_cases hl : a i < z.1 i
  · rw [hF _ _ hl, zero_mul]
  · have hr : b i < z.2 i := by omega
    rw [hG _ _ hr, mul_zero]

theorem fits_pow {cap : σ → ℕ} {Q : MvPowerSeries σ R} (hQ : Fits cap Q) (m : ℕ) :
    Fits (fun i => m * cap i) (Q ^ m) := by
  classical
  induction m with
  | zero =>
    intro n i overflow
    have neq : n ≠ 0 := by
      intro h
      simp [h] at overflow
    rw [pow_zero, coeff_one, if_neg neq]
  | succ m ih =>
    rw [pow_succ]
    simpa only [Nat.succ_mul] using fits_mul ih hQ

/-- The finite coefficient box for the numerator is invariant under the
residue step at a fixed denominator. -/
theorem fits_cartier_numerator {cap : σ → ℕ} {P Q : MvPowerSeries σ R}
    (hP : Fits cap P) (hQ : Fits cap Q)
    (q : ℕ) (hq : q ≠ 0) (d : σ →₀ ℕ) :
    Fits cap (cartier q d (P * Q ^ (q - 1))) := by
  have transfer := fits_mul hP (fits_pow hQ (q - 1))
  have bound (i : σ) : cap i + (q - 1) * cap i = q * cap i := by
    conv_rhs => rw [show q = q - 1 + 1 by omega]
    rw [Nat.add_mul, Nat.one_mul, add_comm]
  intro n i out
  rw [coeff_cartier]
  apply transfer _ i
  simp only [bound, Finsupp.add_apply, Finsupp.nsmul_apply, nsmul_eq_mul]
  exact (Nat.mul_lt_mul_of_pos_left out (Nat.pos_of_ne_zero hq)).trans_le
    (Nat.le_add_right _ _)

/-- For a radix that is a power of the characteristic and acts trivially
on coefficients, the denominator really has the needed Frobenius identity. -/
theorem expand_eq_power_of_fixed_coefficients (p b : ℕ) [ExpChar R p] (hp : p ≠ 0)
    (fixed : ∀ x : R, x ^ p ^ b = x) (Q : MvPowerSeries σ R) :
    expand (p ^ b) (pow_ne_zero b hp) Q = Q ^ p ^ b := by
  have h : iterateFrobenius R p b = RingHom.id R := RingHom.ext fun x => fixed x
  simpa only [h, map_id, RingHom.id_apply] using
    map_iterateFrobenius_expand p hp Q b

theorem finite_field_cartier_quotient_step {K : Type*} [Field K] [Fintype K]
    (p b : ℕ) [ExpChar K p] (hp : p ≠ 0) (size : Fintype.card K = p ^ b)
    (d : σ →₀ ℕ) (bounded : ∀ i, d i < p ^ b)
    (P Q I : MvPowerSeries σ K) (inverse : Q * I = 1) :
    cartier (p ^ b) d (P * I) = cartier (p ^ b) d (P * Q ^ (p ^ b - 1)) * I := by
  apply cartier_quotient_step (p ^ b) (pow_ne_zero b hp) d bounded P Q I inverse
  apply expand_eq_power_of_fixed_coefficients p b hp
  intro x
  rw [← size, FiniteField.pow_card]

end PvsNP.CartierLinearSweep

set_option autoImplicit false

namespace PvsNP.PrimePowerCartier

open MvPowerSeries
open PvsNP.CartierLinearSweep

variable {σ R : Type*} [CommRing R]

/-- Successive radix powers lift the input congruence by one prime-power digit. -/
theorem power_congruence_lifts (p k : ℕ) (A B : R) (base : (p : R) ∣ A - B) :
    (p : R) ^ (k + 1) ∣ A ^ (p ^ k) - B ^ (p ^ k) :=
  dvd_sub_pow_of_dvd_sub base k

/-- Over a ring killed by the indicated prime power, a denominator that
satisfies the residue Frobenius congruence has an exact inflated denominator. -/
theorem inflated_expand (p k : ℕ) (hp : p ≠ 0) (Q : MvPowerSeries σ R)
    (base : (p : MvPowerSeries σ R) ∣ Q ^ p - expand p hp Q)
    (vanish : (p : MvPowerSeries σ R) ^ (k + 1) = 0) :
    expand p hp (Q ^ (p ^ k)) = (Q ^ (p ^ k)) ^ p := by
  have lifted := power_congruence_lifts p k (Q ^ p) (expand p hp Q) base
  rw [vanish, zero_dvd_iff, sub_eq_zero, ← pow_mul, Nat.mul_comm p, pow_mul] at lifted
  rw [map_pow]
  exact lifted.symm

/-- The denominator Frobenius congruence modulo the residue prime holds
coefficientwise over an arbitrary prime-power residue ring. -/
theorem zmod_residue_expand_dvd {p : ℕ} [Fact p.Prime] (k : ℕ)
    (Q : MvPowerSeries σ (ZMod (p ^ (k + 1)))) (hp : p ≠ 0) :
    (p : MvPowerSeries σ (ZMod (p ^ (k + 1)))) ∣ Q ^ p - expand p hp Q := by
  classical
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp⟩
  let reduce : ZMod (p ^ (k + 1)) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)
  let F := Q ^ p - expand p hp Q
  have H : MvPowerSeries.map reduce F = 0 := by
    have e : expand p hp (MvPowerSeries.map reduce Q) = (MvPowerSeries.map reduce Q) ^ p := by
      simpa only [pow_one] using
        (expand_eq_power_of_fixed_coefficients p 1 hp
          (fun x : ZMod p => by simpa only [pow_one] using ZMod.pow_card x)
          (MvPowerSeries.map reduce Q))
    change MvPowerSeries.map reduce (Q ^ p - expand p hp Q) = 0
    rw [map_sub, map_pow, map_expand, e, sub_self]
  have factor (d : σ →₀ ℕ) : (p : ZMod (p ^ (k + 1))) ∣ coeff d F := by
    let c := coeff d F
    have hc : reduce c = 0 := by
      change reduce (coeff d F) = 0
      rw [← coeff_map, H, coeff_zero]
    have hn : (c.val : ZMod p) = 0 := by
      rw [← map_natCast reduce c.val, ZMod.natCast_zmod_val, hc]
    obtain ⟨j, hj⟩ := (ZMod.natCast_eq_zero_iff c.val p).mp hn
    refine ⟨(j : ZMod (p ^ (k + 1))), ?_⟩
    change c = _
    conv_lhs => rw [← ZMod.natCast_zmod_val c, hj, Nat.cast_mul]
  choose g hg using factor
  let G : MvPowerSeries σ (ZMod (p ^ (k + 1))) := g
  refine ⟨G, ?_⟩
  ext d
  rw [← map_natCast (C : ZMod (p ^ (k + 1)) →+* MvPowerSeries σ (ZMod (p ^ (k + 1)))) p,
    coeff_C_mul]
  exact hg d

/-- An inflated denominator is an exact Frobenius denominator even when
the original coefficient ring is not a field. -/
theorem zmod_inflated_expand {p : ℕ} [Fact p.Prime] (k : ℕ)
    (Q : MvPowerSeries σ (ZMod (p ^ (k + 1)))) (hp : p ≠ 0) :
    expand p hp (Q ^ (p ^ k)) = (Q ^ (p ^ k)) ^ p := by
  apply inflated_expand p k hp Q (zmod_residue_expand_dvd k Q hp)
  rw [← map_natCast (C : ZMod (p ^ (k + 1)) →+* MvPowerSeries σ (ZMod (p ^ (k + 1)))) p,
    ← map_pow, ← Nat.cast_pow, ZMod.natCast_self, map_zero]

/-- A Cartier step over the prime-power residue ring, with the fixed
inflated denominator retained and only the numerator transformed. -/
theorem zmod_cartier_step {p : ℕ} [Fact p.Prime] (k : ℕ) (hp : p ≠ 0)
    (d : σ →₀ ℕ) (digits : ∀ i, d i < p)
    (P Q Inv : MvPowerSeries σ (ZMod (p ^ (k + 1)))) (inverse : Q * Inv = 1) :
    cartier p d (P * Inv ^ (p ^ k)) =
      cartier p d (P * (Q ^ (p ^ k)) ^ (p - 1)) * Inv ^ (p ^ k) := by
  apply cartier_quotient_step p hp d digits P (Q ^ (p ^ k)) (Inv ^ (p ^ k))
  · rw [← mul_pow, inverse, one_pow]
  · exact zmod_inflated_expand k Q hp

/-- The original rational series is represented with the inflated
denominator by multiplying its numerator by the complementary power. -/
theorem inflate_original (p k : ℕ) (hp : p ≠ 0)
    (P Q Inv : MvPowerSeries σ R) (inverse : Q * Inv = 1) :
    P * Inv = (P * Q ^ (p ^ k - 1)) * Inv ^ (p ^ k) := by
  have h : p ^ k - 1 + 1 = p ^ k :=
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero k hp))
  have invPow : Inv ^ (p ^ k) = Inv ^ (p ^ k - 1) * Inv := by rw [← pow_succ, h]
  calc
    _ = P * (Q * Inv) ^ (p ^ k - 1) * Inv := by rw [inverse, one_pow, mul_one]
    _ = (P * Q ^ (p ^ k - 1)) * Inv ^ (p ^ k) := by
      rw [mul_pow, invPow]
      ac_rfl

/-- Both the inflated numerator and denominator live in the same enlarged
coefficient box when the original numerator and denominator share a bound. -/
theorem inflated_fits (p k : ℕ) (hp : p ≠ 0) {cap : σ → ℕ}
    {P Q : MvPowerSeries σ R} (num : Fits cap P) (den : Fits cap Q) :
    Fits (fun i => p ^ k * cap i) (P * Q ^ (p ^ k - 1)) ∧
      Fits (fun i => p ^ k * cap i) (Q ^ (p ^ k)) := by
  refine ⟨?_, fits_pow den _⟩
  have h : p ^ k - 1 + 1 = p ^ k :=
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero k hp))
  have eq (i : σ) : cap i + (p ^ k - 1) * cap i = p ^ k * cap i := by
    calc
      _ = (p ^ k - 1) * cap i + cap i := Nat.add_comm _ _
      _ = (p ^ k - 1 + 1) * cap i := (Nat.succ_mul ..).symm
      _ = _ := by rw [h]
  simpa only [eq] using fits_mul num (fits_pow den (p ^ k - 1))

/-- The enlarged box remains invariant at every radix digit. -/
theorem inflated_cartier_fits (p k : ℕ) (hp : p ≠ 0) (d : σ →₀ ℕ) {cap : σ → ℕ}
    {P Q : MvPowerSeries σ R} (num : Fits (fun i => p ^ k * cap i) P) (den : Fits cap Q) :
    Fits (fun i => p ^ k * cap i) (cartier p d (P * (Q ^ (p ^ k)) ^ (p - 1))) :=
  fits_cartier_numerator num (fits_pow den _) p hp d

end PvsNP.PrimePowerCartier

set_option autoImplicit false

namespace PvsNP.LinearExponentCartier

open MvPowerSeries PvsNP.CartierLinearSweep

variable {σ R : Type*} [CommRing R]

/-- Doubling the precision gives a common exponent large enough for every
term of the truncated binomial expansion after a Cartier section. -/
theorem twice_precision_cap (p precision : ℕ) (radix : 2 ≤ p) :
    let M := 2 * precision
    let e := (M + p - 1) / p
    M ≤ p * e ∧ ∀ j < precision, e + j ≤ M := by
  dsimp only
  have hp : 0 < p := by omega
  have rest := Nat.mod_lt (2 * precision + p - 1) hp
  have sum := Nat.mod_add_div (2 * precision + p - 1) p
  have pM : 2 * precision ≤ p * precision := Nat.mul_le_mul_right _ radix
  have ceil_bound : (2 * precision + p - 1) / p ≤ precision := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    change 2 * precision + p - 1 < (precision + 1) * p
    rw [show (precision + 1) * p = p * precision + p by ring]
    omega
  constructor
  · omega
  · intro j hj
    omega

private theorem fits_section {cap : σ → ℕ} {F : MvPowerSeries σ R}
    {p : ℕ} (hp : 0 < p) (digits : σ →₀ ℕ)
    (source : Fits (fun i => p * cap i) F) :
    Fits cap (cartier p digits F) := by
  intro n i hni
  rw [coeff_cartier]
  apply source _ i
  simp only [Finsupp.add_apply, Finsupp.nsmul_apply, nsmul_eq_mul]
  exact (Nat.mul_lt_mul_of_pos_left hni hp).trans_le (Nat.le_add_right _ _)

/-- Before and after returning one binomial term to the common denominator,
its numerator stays in the coefficient box for the common exponent. -/
theorem binomial_term_fits {p M e j : ℕ} (hp : 0 < p) (cover : M ≤ p * e)
    (room : e + j ≤ M) (digits : σ →₀ ℕ) {cap : σ → ℕ}
    {P Q Δ : MvPowerSeries σ R} (num : Fits (fun i => M * cap i) P)
    (den : Fits cap Q) (defect : Fits (fun i => p * cap i) Δ) :
    Fits (fun i => M * cap i)
      (cartier p digits (P * Q ^ (p * e - M) * Δ ^ j) * Q ^ (M - (e + j))) := by
  have h₀ (i : σ) :
      M * cap i + (p * e - M) * cap i + j * (p * cap i) = p * ((e + j) * cap i) := by
    calc
      _ = (M + (p * e - M)) * cap i + j * (p * cap i) := by rw [Nat.add_mul]
      _ = _ := by rw [Nat.add_sub_of_le cover]; ring
  have hb : Fits (fun i => p * ((e + j) * cap i))
      (P * Q ^ (p * e - M) * Δ ^ j) := by
    simpa only [h₀] using
      fits_mul (fits_mul num (fits_pow den (p * e - M))) (fits_pow defect j)
  have h₁ (i : σ) : (e + j) * cap i + (M - (e + j)) * cap i = M * cap i := by
    rw [← Nat.add_mul, Nat.add_sub_of_le room]
  simpa only [h₁] using fits_mul (fits_section hp digits hb) (fits_pow den (M - (e + j)))

/-- The difference between an ordinary power and exponent expansion is
confined to the radix dilation of the original denominator box. -/
theorem radix_defect_fits {p : ℕ} (hp : p ≠ 0) {Q : MvPowerSeries σ R} {cap : σ → ℕ}
    (den : Fits cap Q) : Fits (fun i => p * cap i) (Q ^ p - expand p hp Q) := by
  classical
  intro n i out
  rw [map_sub, fits_pow den p n i out, zero_sub, neg_eq_zero]
  by_cases divides : ∀ j, p ∣ n j
  · let m := n.mapRange (· / p) (Nat.zero_div p)
    have hnm : p • m = n := by
      ext j
      simp only [m, Finsupp.nsmul_apply, nsmul_eq_mul, Finsupp.mapRange_apply]
      exact Nat.mul_div_cancel' (divides j)
    have at_i := congrArg (fun e : σ →₀ ℕ => e i) hnm
    simp only [Finsupp.nsmul_apply, nsmul_eq_mul, Nat.cast_id] at at_i
    have beyond : cap i < m i := by
      apply (Nat.mul_lt_mul_left (Nat.pos_of_ne_zero hp)).mp
      rwa [at_i]
    rw [← hnm, coeff_expand_smul, den m i beyond]
  · push Not at divides
    obtain ⟨j, no⟩ := divides
    exact coeff_expand_of_not_dvd p hp Q no

theorem twice_precision_term_fits (p precision : ℕ) (radix : 2 ≤ p) (digits : σ →₀ ℕ)
    {cap : σ → ℕ} {P Q Δ : MvPowerSeries σ R} (num : Fits (fun i => 2 * precision * cap i) P)
    (den : Fits cap Q) (defect : Fits (fun i => p * cap i) Δ) (j : ℕ) (small : j < precision) :
    let M := 2 * precision
    let e := (M + p - 1) / p
    Fits (fun i => M * cap i)
      (cartier p digits (P * Q ^ (p * e - M) * Δ ^ j) * Q ^ (M - (e + j))) := by
  have cap_bound := twice_precision_cap p precision radix
  exact binomial_term_fits (by omega) cap_bound.1 (cap_bound.2 j small) digits num den defect

theorem twice_precision_radix_term_fits (p precision : ℕ) (radix : 2 ≤ p)
    (digits : σ →₀ ℕ) {cap : σ → ℕ} {P Q : MvPowerSeries σ R}
    (num : Fits (fun i => 2 * precision * cap i) P) (den : Fits cap Q)
    (j : ℕ) (small : j < precision) :
    let M := 2 * precision
    let e := (M + p - 1) / p
    let Δ := Q ^ p - expand p (by omega) Q
    Fits (fun i => M * cap i)
      (cartier p digits (P * Q ^ (p * e - M) * Δ ^ j) * Q ^ (M - (e + j))) :=
  twice_precision_term_fits p precision radix digits num den (radix_defect_fits (by omega) den)
    j small

/-- The usual inverse binomial series truncates exactly when evaluated on
a nilpotent multivariate power series. -/
theorem nilpotent_inverse_pow (m e : ℕ) (he : 0 < e) (A V : MvPowerSeries σ R)
    (nil : A ^ m = 0) (inverse : (1 - A) * V = 1) :
    V ^ e = ∑ j ∈ Finset.range m, C (((e - 1 + j).choose j : ℕ) : R) * A ^ j := by
  classical
  let S := PowerSeries.invOneSubPow R e
  have hA : PowerSeries.HasSubst A := by
    refine ⟨m, ?_⟩
    rw [← map_pow, nil, map_zero]
  have hS : (1 - (PowerSeries.X : PowerSeries R)) ^ e * (S : PowerSeries R) = 1 := by
    have hI : S.inv = (1 - (PowerSeries.X : PowerSeries R)) ^ e := by
      cases e with
      | zero => omega
      | succ e => rfl
    rw [← hI, Units.inv_val]
  have sub_eval : (1 - A) ^ e * PowerSeries.subst A (S : PowerSeries R) = 1 := by
    simpa only [map_mul, map_pow, map_sub, map_one, PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom] using congrArg (PowerSeries.substAlgHom hA) hS
  have power_inverse : (1 - A) ^ e * V ^ e = 1 := by rw [← mul_pow, inverse, one_pow]
  have uniqueness : V ^ e = PowerSeries.subst A (S : PowerSeries R) := by
    calc
      _ = V ^ e * ((1 - A) ^ e * PowerSeries.subst A (S : PowerSeries R)) := by
        rw [sub_eval, mul_one]
      _ = ((1 - A) ^ e * V ^ e) * PowerSeries.subst A (S : PowerSeries R) := by ac_rfl
      _ = _ := by rw [power_inverse, one_mul]
  rw [uniqueness]
  ext n
  rw [PowerSeries.coeff_subst hA, map_sum]
  have support : Function.support (fun j => PowerSeries.coeff j (S : PowerSeries R) •
      coeff n (A ^ j)) ⊆ (Finset.range m : Set ℕ) := by
    intro j hj
    by_contra not_range
    have out := Nat.le_of_not_gt (fun smaller => not_range (Finset.mem_range.mpr smaller))
    apply hj
    change PowerSeries.coeff j (S : PowerSeries R) • coeff n (A ^ j) = 0
    rw [pow_eq_zero_of_le out nil, coeff_zero, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ support]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_C_mul]
  change PowerSeries.coeff j (S : PowerSeries R) * coeff n (A ^ j) = _
  rw [show (S : PowerSeries R) = PowerSeries.mk (fun n => ↑((e - 1 + n).choose (e - 1))) from
    PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos R e he,
    PowerSeries.coeff_mk, Nat.choose_symm_add]

private theorem section_sum {ι : Type*} (grid : Finset ι) (F : ι → MvPowerSeries σ R)
    (p : ℕ) (d : σ →₀ ℕ) :
    cartier p d (∑ j ∈ grid, F j) = ∑ j ∈ grid, cartier p d (F j) := by
  ext n
  rw [coeff_cartier, map_sum, map_sum]
  exact Finset.sum_congr rfl (fun j _ => (coeff_cartier p d n (F j)).symm)

private theorem section_C_mul (p : ℕ) (d : σ →₀ ℕ) (c : R) (F : MvPowerSeries σ R) :
    cartier p d (C c * F) = C c * cartier p d F := by
  ext n
  rw [coeff_cartier, coeff_C_mul, coeff_C_mul, coeff_cartier]

/-- The complete section identity using a common denominator with a
linear-size exponent and a nilpotent radix defect. -/
theorem bounded_cartier_step (p m M e : ℕ) (hp : p ≠ 0) (he : 0 < e)
    (cover : M ≤ p * e) (room : ∀ j < m, e + j ≤ M)
    (d : σ →₀ ℕ) (digits : ∀ i, d i < p) (P Q Inv : MvPowerSeries σ R)
    (inverse : Q * Inv = 1) (nil : (Q ^ p - expand p hp Q) ^ m = 0) :
    let Δ := Q ^ p - expand p hp Q
    cartier p d (P * Inv ^ M) =
      (∑ j ∈ Finset.range m, C (((e - 1 + j).choose j : ℕ) : R) *
        cartier p d (P * Q ^ (p * e - M) * (-Δ) ^ j) * Q ^ (M - (e + j))) * Inv ^ M := by
  classical
  let U := expand p hp Q
  let V := expand p hp Inv
  let Δ := Q ^ p - U
  let W := Inv ^ p * U
  let A := -Δ * V
  let c (j : ℕ) : R := ((e - 1 + j).choose j : ℕ)
  change cartier p d (P * Inv ^ M) =
    (∑ j ∈ Finset.range m, C (c j) * cartier p d (P * Q ^ (p * e - M) * (-Δ) ^ j) *
      Q ^ (M - (e + j))) * Inv ^ M
  have hUV : U * V = 1 := by
    dsimp only [U, V]
    rw [← map_mul, inverse, map_one]
  have hA : A ^ m = 0 := by
    have hneg : (-Δ) ^ m = 0 := by
      rw [← neg_one_mul Δ, mul_pow, show Δ ^ m = 0 from nil, mul_zero]
    rw [show A = -Δ * V from rfl, mul_pow, hneg, zero_mul]
  have hW : (1 - A) * W = 1 := by
    change (1 - (-Δ * V)) * (Inv ^ p * U) = 1
    calc
      _ = (U * V + Δ * V) * (Inv ^ p * U) := by rw [hUV, neg_mul, sub_neg_eq_add]
      _ = (U + Δ) * Inv ^ p * (U * V) := by ring
      _ = Q ^ p * Inv ^ p := by rw [hUV, mul_one]; dsimp only [Δ]; ring
      _ = _ := by rw [← mul_pow, inverse, one_pow]
  have hwv : Inv ^ p = W * V := by
    change Inv ^ p = (Inv ^ p * U) * V
    rw [mul_assoc, hUV, mul_one]
  have hWpow := nilpotent_inverse_pow m e he A W hA hW
  have folded : (Inv ^ p) ^ e =
      ∑ j ∈ Finset.range m, C (c j) * (-Δ) ^ j * V ^ (e + j) := by
    rw [hwv, mul_pow, hWpow, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [show A = -Δ * V from rfl, mul_pow, pow_add]
    unfold c
    ac_rfl
  have expandI : Inv ^ M = Q ^ (p * e - M) * (Inv ^ p) ^ e := by
    calc
      _ = (Q * Inv) ^ (p * e - M) * Inv ^ M := by rw [inverse, one_pow, one_mul]
      _ = _ := by rw [mul_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel cover, pow_mul]
  have source : P * Inv ^ M = ∑ j ∈ Finset.range m,
      C (c j) * (P * Q ^ (p * e - M) * (-Δ) ^ j) * expand p hp (Inv ^ (e + j)) := by
    rw [expandI, folded, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_pow, show expand p hp Inv = V from rfl]
    ac_rfl
  rw [source, section_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [cartier_expand_mul p hp d digits, section_C_mul, mul_assoc (C (c j) * _)]
  have r := room j (Finset.mem_range.mp hj)
  have cancel : Q ^ (M - (e + j)) * Inv ^ M = Inv ^ (e + j) := by
    calc
      _ = Q ^ (M - (e + j)) * (Inv ^ (M - (e + j)) * Inv ^ (e + j)) := by
        rw [← pow_add, Nat.sub_add_cancel r]
      _ = _ := by rw [← mul_assoc, ← mul_pow, inverse, one_pow, one_mul]
  rw [cancel]

/-- The coarse coefficient bound holds for the whole returned numerator. -/
theorem bounded_numerator_fits (p m M e : ℕ) (hp : 0 < p) (cover : M ≤ p * e)
    (room : ∀ j < m, e + j ≤ M) (d : σ →₀ ℕ) {cap : σ → ℕ} {P Q : MvPowerSeries σ R}
    (num : Fits (fun i => M * cap i) P) (den : Fits cap Q) :
    let Δ := Q ^ p - expand p hp.ne' Q
    Fits (fun i => M * cap i)
      (∑ j ∈ Finset.range m, C (((e - 1 + j).choose j : ℕ) : R) *
        cartier p d (P * Q ^ (p * e - M) * (-Δ) ^ j) * Q ^ (M - (e + j))) := by
  let Δ := Q ^ p - expand p hp.ne' Q
  have neg_defect : Fits (fun i => p * cap i) (-Δ) := by
    intro n i out
    rw [map_neg, radix_defect_fits hp.ne' den n i out, neg_zero]
  change Fits (fun i => M * cap i)
    (∑ j ∈ Finset.range m, C (((e - 1 + j).choose j : ℕ) : R) *
      cartier p d (P * Q ^ (p * e - M) * (-Δ) ^ j) * Q ^ (M - (e + j)))
  intro n i out
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have pure := binomial_term_fits hp cover (room j (Finset.mem_range.mp hj)) d num den neg_defect
  rw [mul_assoc, coeff_C_mul, pure n i out, mul_zero]

theorem zmod_radix_defect_nilpotent {p : ℕ} [Fact p.Prime] (k : ℕ) (hp : p ≠ 0)
    (Q : MvPowerSeries σ (ZMod (p ^ (k + 1)))) :
    (Q ^ p - expand p hp Q) ^ (k + 1) = 0 := by
  obtain ⟨F, eq⟩ := PvsNP.PrimePowerCartier.zmod_residue_expand_dvd k Q hp
  rw [eq, mul_pow]
  have kill : (p : MvPowerSeries σ (ZMod (p ^ (k + 1)))) ^ (k + 1) = 0 := by
    rw [← map_natCast (C : ZMod (p ^ (k + 1)) →+* MvPowerSeries σ (ZMod (p ^ (k + 1)))) p,
      ← map_pow, ← Nat.cast_pow, ZMod.natCast_self, map_zero]
  rw [kill, zero_mul]

/-- Over each prime-power residue ring, twice the precision suffices for
an exact Cartier step with a common denominator. -/
theorem zmod_linear_exponent_step {p : ℕ} [Fact p.Prime] (k : ℕ) (hp : p ≠ 0)
    (d : σ →₀ ℕ) (digits : ∀ i, d i < p)
    (P Q Inv : MvPowerSeries σ (ZMod (p ^ (k + 1)))) (inverse : Q * Inv = 1) :
    let M := 2 * (k + 1)
    let e := (M + p - 1) / p
    let Δ := Q ^ p - expand p hp Q
    cartier p d (P * Inv ^ M) =
      (∑ j ∈ Finset.range (k + 1), C (((e - 1 + j).choose j : ℕ) : ZMod (p ^ (k + 1))) *
        cartier p d (P * Q ^ (p * e - M) * (-Δ) ^ j) * Q ^ (M - (e + j))) * Inv ^ M := by
  let M := 2 * (k + 1)
  let e := (M + p - 1) / p
  have bd := twice_precision_cap p (k + 1) (Fact.out : Nat.Prime p).two_le
  have cover : M ≤ p * e := bd.1
  have he : 0 < e := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at cover
    omega
  exact bounded_cartier_step p (k + 1) M e hp he cover bd.2 d digits P Q Inv inverse
    (zmod_radix_defect_nilpotent k hp Q)

end PvsNP.LinearExponentCartier

theorem solution {σ : Type} {p : ℕ} [Fact p.Prime] (k : ℕ) (hp : p ≠ 0)
    (d : σ →₀ ℕ) (digits : ∀ i, d i < p)
    (P Q Inv : MvPowerSeries σ (ZMod (p ^ (k + 1)))) (inverse : Q * Inv = 1)
    (cap : σ → ℕ)
    (num : ∀ n i, (2 * (k + 1)) * cap i < n i → coeff n P = 0)
    (den : ∀ n i, cap i < n i → coeff n Q = 0) :
    let sectionAt : MvPowerSeries σ (ZMod (p ^ (k + 1))) →
        MvPowerSeries σ (ZMod (p ^ (k + 1))) :=
      fun S n => coeff (p • n + d) S
    let M := 2 * (k + 1)
    let e := (M + p - 1) / p
    let Δ := Q ^ p - expand p hp Q
    let next := ∑ j ∈ Finset.range (k + 1), C (((e - 1 + j).choose j : ℕ) : ZMod (p ^ (k + 1))) *
      sectionAt (P * Q ^ (p * e - M) * (-Δ) ^ j) * Q ^ (M - (e + j))
    sectionAt (P * Inv ^ M) = next * Inv ^ M ∧
      ∀ n i, M * cap i < n i → coeff n next = 0 := by
  refine ⟨PvsNP.LinearExponentCartier.zmod_linear_exponent_step k hp d digits P Q Inv inverse, ?_⟩
  have arithmetic := PvsNP.LinearExponentCartier.twice_precision_cap p (k + 1)
    (Fact.out : Nat.Prime p).two_le
  exact PvsNP.LinearExponentCartier.bounded_numerator_fits p (k + 1) _ _
    (Nat.pos_of_ne_zero hp) arithmetic.1 arithmetic.2 d num den
