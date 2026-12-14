-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_6_6_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T08:33:22.963797+00:00
-- url     : https://prove2.me/submissions/69c9e771-fdec-4063-b9d2-a6d7d615b21c

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_4d.hex_d9.Def_RamanujanLostNotebook_PartI_ch06_ch6LeastZero
import Definitions.hex_34.hex_a8.Def_RamanujanLostNotebook_PartI_ch06_ch6RRDen
import Definitions.hex_90.hex_32.Def_RamanujanLostNotebook_PartI_ch06_ch6RRNum
import Definitions.hex_0e.hex_6b.Def_RamanujanLostNotebook_PartI_ch06_ch6Zero
import Definitions.hex_cf.hex_00.Def_RamanujanLostNotebook_PartI_ch06_ch6ZeroExpansion
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_99.hex_ac.Def_RNotes_P2M_PartI_ch6_rr_real_zero
import Mathlib
import Definitions.hex_05.hex_96.Def_RamanujanLostNotebook_PartI_ch06_ch6ApproxF

section

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_6_3_approximation`

Title: Algebraic approximation to q₀.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.6.3, p. 167, eq. (6.6.8).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open RNotes RNotes.PartII.Chapter01
open Filter Topology
open scoped BigOperators Topology

noncomputable section

/-- `E_a(q) = 1 - (a-1)q - (2a+1)q²`. -/
def Ea (a q : ℝ) : ℝ := 1 - (a-1)*q - (2*a+1)*q^2

/-- The degree-8 Hermite–Padé factor `M_a(q)`. -/
def Ma (a q : ℝ) : ℝ :=
  1 - 2*q + 2*q^2 - a*q^3 - 4*q^3 + 2*a*q^4 + 7*q^4 - 4*a*q^5 - 10*q^5
    + 9*a*q^6 + 16*q^6 - 17*a*q^7 + a^2*q^8

/-- The remainder `R_a(q)` of the Hermite–Padé division. -/
def Ra (a q : ℝ) : ℝ :=
  2*a^3*q^10 + a^2*q^10 - 35*a^2*q^9 - 17*a*q^9 + 58*a*q^8 + 16*q^8 - 26*q^7

/-- `Π_a(q) = D_a(q) - a q (1-q²)(1-q³) + a² q⁴ (1-q³) - a³ q⁹`. -/
def Pi_a (a q : ℝ) : ℝ :=
  (1-q)*(1-q^2)*(1-q^3) - a*q*(1-q^2)*(1-q^3) + a^2*q^4*(1-q^3) - a^3*q^9

/-- `D_a(q) = (1-q)(1-q²)(1-q³)`. -/
def Da (a q : ℝ) : ℝ := (1-q)*(1-q^2)*(1-q^3)

/-- H1: the square root is between `a+2` and `a+3`. -/
theorem sqrt_lo (a : ℝ) (ha : 100 ≤ a) : a + 2 ≤ Real.sqrt ((a+1)*(a+5)) := by
  rw [Real.le_sqrt (by linarith) (by nlinarith)]
  nlinarith

/-- H1: the square root is at most `a+3`. -/
theorem sqrt_hi (a : ℝ) (ha : 100 ≤ a) : Real.sqrt ((a+1)*(a+5)) ≤ a + 3 := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith

/-- H1: `s² = (a+1)(a+5)`. -/
theorem sqrt_sq (a : ℝ) (ha : 0 ≤ a) : (Real.sqrt ((a+1)*(a+5)))^2 = (a+1)*(a+5) :=
  Real.sq_sqrt (by nlinarith)

/-- H1: `1/(a+1) ≤ f ≤ 1/a`. -/
theorem f_bounds (a : ℝ) (ha : 100 ≤ a) :
    1/(a+1) ≤ ch6ApproxF a ∧ ch6ApproxF a ≤ 1/a := by
  have hden : 0 < a - 1 + Real.sqrt ((a+1)*(a+5)) := by
    have h := sqrt_lo a ha
    linarith
  constructor
  · unfold ch6ApproxF
    rw [div_le_div_iff₀ (by linarith : (0:ℝ) < a+1) hden]
    have h := sqrt_hi a ha
    nlinarith
  · unfold ch6ApproxF
    rw [div_le_div_iff₀ hden (by linarith : (0:ℝ) < a)]
    have h := sqrt_lo a ha
    nlinarith

/-- H2: `E_a(f) = 0`. -/
theorem Ea_f (a : ℝ) (ha : 100 ≤ a) : Ea a (ch6ApproxF a) = 0 := by
  have hs := sqrt_sq a (by linarith)
  have hden : a - 1 + Real.sqrt ((a+1)*(a+5)) ≠ 0 := by
    have h := sqrt_lo a ha
    linarith
  unfold Ea ch6ApproxF
  field_simp [hden]
  nlinarith [hs]

/-- H3a: the Hermite–Padé division. -/
theorem Pi_eq (a q : ℝ) : Pi_a a q = Ea a q * Ma a q + Ra a q := by
  unfold Pi_a Ea Ma Ra
  ring

/-- H3b: `E_a(q) - E_a(f) = (f-q)*((a-1)+(2a+1)(q+f))`. -/
theorem Ea_sub (a q : ℝ) :
    Ea a q - Ea a (ch6ApproxF a) =
      (ch6ApproxF a - q) * ((a-1) + (2*a+1)*(q + ch6ApproxF a)) := by
  unfold Ea ch6ApproxF
  ring

/-- H3c: `(1 - t1 + t2 - t3) * D = Π`. -/
theorem N3_mul_D (a q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (1 - tR a q 1 + tR a q 2 - tR a q 3) * Da a q = Pi_a a q := by
  have h1 : 1 - q ≠ 0 := by linarith
  have h2 : 1 - q^2 ≠ 0 := by
    have := pow_lt_one₀ hq0 hq1 (by norm_num : (2:ℕ) ≠ 0)
    linarith
  have h3 : 1 - q^3 ≠ 0 := by
    have := pow_lt_one₀ hq0 hq1 (by norm_num : (3:ℕ) ≠ 0)
    linarith
  have hp1 : (∏ k ∈ Finset.range 1, (1 - q * q^k)) = 1 - q := by
    simp [Finset.prod_range_one]
  have hp2 : (∏ k ∈ Finset.range 2, (1 - q * q^k)) = (1-q)*(1-q^2) := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]; ring
  have hp3 : (∏ k ∈ Finset.range 3, (1 - q * q^k)) = (1-q)*(1-q^2)*(1-q^3) := by
    rw [Finset.prod_range_succ, hp2]; ring
  simp only [tR, Da, Pi_a]
  rw [hp1, hp2, hp3]
  field_simp [h1, h2, h3]
  ring

/-- Monomial bound used for the remainder and the denominator factor. -/
theorem monom_bound (a q : ℝ) (ha : 100 ≤ a) (hq0 : 0 ≤ q) (hq : q ≤ 3/(2*a))
    (i j : ℕ) (hij : i ≤ j) :
    a^i * q^j ≤ (3/2)^j / a^(j-i) := by
  have ha0 : 0 < a := by linarith
  have haq : a*q ≤ 3/2 := by
    have h := mul_le_mul_of_nonneg_left hq (le_of_lt ha0)
    have h' : a * (3/(2*a)) = 3/2 := by field_simp
    linarith
  have hji : j = i + (j-i) := by omega
  calc a^i * q^j = a^i * q^(i + (j-i)) := by conv_lhs => rw [hji]
    _ = a^i * (q^i * q^(j-i)) := by rw [pow_add]
    _ = (a*q)^i * q^(j-i) := by rw [mul_pow]; ring
    _ ≤ (3/2)^i * (3/(2*a))^(j-i) := by
        apply mul_le_mul
        · exact pow_le_pow_left₀ (mul_nonneg (le_of_lt ha0) hq0) haq i
        · exact pow_le_pow_left₀ hq0 hq (j-i)
        · positivity
        · positivity
    _ = (3/2)^j / a^(j-i) := by
        have h2a : (3:ℝ)/(2*a) = (3/2) * a⁻¹ := by field_simp
        rw [h2a, mul_pow, inv_pow]
        rw [show (3/2:ℝ)^i * ((3/2)^(j-i) * (a^(j-i))⁻¹)
              = ((3/2)^i * (3/2)^(j-i)) * (a^(j-i))⁻¹ by ring]
        rw [show (3/2:ℝ)^i * (3/2)^(j-i) = (3/2)^j by rw [← pow_add, show i + (j-i) = j by omega]]
        ring

/-- Monomial bound with `a⁻⁷`. -/
theorem monom_bound7 (a q : ℝ) (ha : 100 ≤ a) (hq0 : 0 ≤ q) (hq : q ≤ 3/(2*a))
    (i j : ℕ) (hij : i + 7 ≤ j) :
    a^i * q^j ≤ (3/2)^j / a^7 := by
  have h := monom_bound a q ha hq0 hq i j (by omega)
  have haj : a^7 ≤ a^(j-i) := pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ a) (by omega)
  calc a^i * q^j ≤ (3/2)^j / a^(j-i) := h
    _ ≤ (3/2)^j / a^7 := by
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) _) haj

/-- Monomial bound with `100⁻⁽ʲ⁻ⁱ⁾`. -/
theorem monom_bound100 (a q : ℝ) (ha : 100 ≤ a) (hq0 : 0 ≤ q) (hq : q ≤ 3/(2*a))
    (i j : ℕ) (hij : i ≤ j) :
    a^i * q^j ≤ (3/2)^j / 100^(j-i) := by
  have h := monom_bound a q ha hq0 hq i j hij
  have h100 : (100:ℝ)^(j-i) ≤ a^(j-i) := pow_le_pow_left₀ (by norm_num) ha _
  calc a^i * q^j ≤ (3/2)^j / a^(j-i) := h
    _ ≤ (3/2)^j / 100^(j-i) := by
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) _) h100

/-- H4: `|R_a(q)| ≤ 4600/a⁷` on `0 ≤ q ≤ 3/(2a)`. -/
theorem Ra_bound (a q : ℝ) (ha : 100 ≤ a) (hq0 : 0 ≤ q) (hq : q ≤ 3/(2*a)) :
    |Ra a q| ≤ 4600/a^7 := by
  have ha0 : 0 < a := by linarith
  have e1 : a^3 * q^10 ≤ (3/2)^10 / a^7 := monom_bound7 a q ha hq0 hq 3 10 (by norm_num)
  have e2 : a^2 * q^10 ≤ (3/2)^10 / a^7 := monom_bound7 a q ha hq0 hq 2 10 (by norm_num)
  have e3 : a^2 * q^9 ≤ (3/2)^9 / a^7 := monom_bound7 a q ha hq0 hq 2 9 (by norm_num)
  have e4 : a * q^9 ≤ (3/2)^9 / a^7 := by
    have h := monom_bound7 a q ha hq0 hq 1 9 (by norm_num); simpa using h
  have e5 : a * q^8 ≤ (3/2)^8 / a^7 := by
    have h := monom_bound7 a q ha hq0 hq 1 8 (by norm_num); simpa using h
  have e6 : q^8 ≤ (3/2)^8 / a^7 := by
    have h := monom_bound7 a q ha hq0 hq 0 8 (by norm_num); simpa using h
  have e7 : q^7 ≤ (3/2)^7 / a^7 := by
    have h := monom_bound7 a q ha hq0 hq 0 7 (by norm_num); simpa using h
  have n1 : 0 ≤ a^3 * q^10 := by positivity
  have n2 : 0 ≤ a^2 * q^10 := by positivity
  have n3 : 0 ≤ a^2 * q^9 := by positivity
  have n4 : 0 ≤ a * q^9 := by positivity
  have n5 : 0 ≤ a * q^8 := by positivity
  have n6 : 0 ≤ q^8 := by positivity
  have n7 : 0 ≤ q^7 := by positivity
  have e1' : a^3*q^10 * a^7 ≤ (3/2)^10 := by
    have h := e1; rwa [le_div_iff₀ (pow_pos ha0 7)] at h
  have e2' : a^2*q^10 * a^7 ≤ (3/2)^10 := by
    have h := e2; rwa [le_div_iff₀ (pow_pos ha0 7)] at h
  have e3' : a^2*q^9 * a^7 ≤ (3/2)^9 := by
    have h := e3; rwa [le_div_iff₀ (pow_pos ha0 7)] at h
  have e4' : a*q^9 * a^7 ≤ (3/2)^9 := by
    have h := e4; rwa [le_div_iff₀ (pow_pos ha0 7)] at h
  have e5' : a*q^8 * a^7 ≤ (3/2)^8 := by
    have h := e5; rwa [le_div_iff₀ (pow_pos ha0 7)] at h
  have e6' : q^8 * a^7 ≤ (3/2)^8 := by
    have h := e6; rwa [le_div_iff₀ (pow_pos ha0 7)] at h
  have e7' : q^7 * a^7 ≤ (3/2)^7 := by
    have h := e7; rwa [le_div_iff₀ (pow_pos ha0 7)] at h
  have hS : (2*(3/2)^10 + (3/2)^10 + 35*(3/2)^9 + 17*(3/2)^9 + 58*(3/2)^8
      + 16*(3/2)^8 + 26*(3/2)^7 : ℝ) ≤ 4600 := by norm_num
  have p7 : 0 < a^7 := pow_pos ha0 7
  have m1 : 0 ≤ a^3*q^10*a^7 := by positivity
  have m2 : 0 ≤ a^2*q^10*a^7 := by positivity
  have m3 : 0 ≤ a^2*q^9*a^7 := by positivity
  have m4 : 0 ≤ a*q^9*a^7 := by positivity
  have m5 : 0 ≤ a*q^8*a^7 := by positivity
  have m6 : 0 ≤ q^8*a^7 := by positivity
  have m7 : 0 ≤ q^7*a^7 := by positivity
  have hR : Ra a q * a^7 = 2*(a^3*q^10*a^7) + a^2*q^10*a^7 - 35*(a^2*q^9*a^7)
      - 17*(a*q^9*a^7) + 58*(a*q^8*a^7) + 16*(q^8*a^7) - 26*(q^7*a^7) := by
    unfold Ra; ring
  have hmain : |Ra a q * a^7| ≤ 4600 := by
    rw [abs_le, hR]
    constructor <;> linarith [e1', e2', e3', e4', e5', e6', e7', m1, m2, m3, m4, m5, m6, m7, hS]
  rw [le_div_iff₀ p7]
  calc |Ra a q| * a^7 = |Ra a q * a^7| := by rw [abs_mul, abs_of_pos p7]
    _ ≤ 4600 := hmain

/-- H4: `M_a(q) ≥ 1/2` on `0 ≤ q ≤ 3/(2a)`. -/
theorem Ma_bound (a q : ℝ) (ha : 100 ≤ a) (hq0 : 0 ≤ q) (hq : q ≤ 3/(2*a)) :
    1/2 ≤ Ma a q := by
  have e0 : q ≤ (3/2)^1 / 100^1 := by
    have h := monom_bound100 a q ha hq0 hq 0 1 (by norm_num); simpa using h
  have e1 : q^2 ≤ (3/2)^2 / 100^2 := by
    have h := monom_bound100 a q ha hq0 hq 0 2 (by norm_num); simpa using h
  have e2 : a*q^3 ≤ (3/2)^3 / 100^2 := by
    have h := monom_bound100 a q ha hq0 hq 1 3 (by norm_num); simpa using h
  have e3 : q^3 ≤ (3/2)^3 / 100^3 := by
    have h := monom_bound100 a q ha hq0 hq 0 3 (by norm_num); simpa using h
  have e4 : a*q^4 ≤ (3/2)^4 / 100^3 := by
    have h := monom_bound100 a q ha hq0 hq 1 4 (by norm_num); simpa using h
  have e5 : q^4 ≤ (3/2)^4 / 100^4 := by
    have h := monom_bound100 a q ha hq0 hq 0 4 (by norm_num); simpa using h
  have e6 : a*q^5 ≤ (3/2)^5 / 100^4 := by
    have h := monom_bound100 a q ha hq0 hq 1 5 (by norm_num); simpa using h
  have e7 : q^5 ≤ (3/2)^5 / 100^5 := by
    have h := monom_bound100 a q ha hq0 hq 0 5 (by norm_num); simpa using h
  have e8 : a*q^6 ≤ (3/2)^6 / 100^5 := by
    have h := monom_bound100 a q ha hq0 hq 1 6 (by norm_num); simpa using h
  have e9 : q^6 ≤ (3/2)^6 / 100^6 := by
    have h := monom_bound100 a q ha hq0 hq 0 6 (by norm_num); simpa using h
  have e10 : a*q^7 ≤ (3/2)^7 / 100^6 := by
    have h := monom_bound100 a q ha hq0 hq 1 7 (by norm_num); simpa using h
  have e11 : a^2*q^8 ≤ (3/2)^8 / 100^6 := by
    have h := monom_bound100 a q ha hq0 hq 2 8 (by norm_num); simpa using h
  have n0 : 0 ≤ q := hq0
  have n1 : 0 ≤ q^2 := by positivity
  have n2 : 0 ≤ a*q^3 := by positivity
  have n3 : 0 ≤ q^3 := by positivity
  have n4 : 0 ≤ a*q^4 := by positivity
  have n5 : 0 ≤ q^4 := by positivity
  have n6 : 0 ≤ a*q^5 := by positivity
  have n7 : 0 ≤ q^5 := by positivity
  have n8 : 0 ≤ a*q^6 := by positivity
  have n9 : 0 ≤ q^6 := by positivity
  have n10 : 0 ≤ a*q^7 := by positivity
  have n11 : 0 ≤ a^2*q^8 := by positivity
  have hS : (2*((3/2)^1/100^1) + 2*((3/2)^2/100^2) + ((3/2)^3/100^2) + 4*((3/2)^3/100^3)
      + 2*((3/2)^4/100^3) + 7*((3/2)^4/100^4) + 4*((3/2)^5/100^4) + 10*((3/2)^5/100^5)
      + 9*((3/2)^6/100^5) + 16*((3/2)^6/100^6) + 17*((3/2)^7/100^6) + ((3/2)^8/100^6) : ℝ) ≤ 1/2 := by
    norm_num
  have habs : |Ma a q - 1| ≤
      (2*((3/2)^1/100^1) + 2*((3/2)^2/100^2) + ((3/2)^3/100^2) + 4*((3/2)^3/100^3)
      + 2*((3/2)^4/100^3) + 7*((3/2)^4/100^4) + 4*((3/2)^5/100^4) + 10*((3/2)^5/100^5)
      + 9*((3/2)^6/100^5) + 16*((3/2)^6/100^6) + 17*((3/2)^7/100^6) + ((3/2)^8/100^6)) := by
    rw [abs_le]
    constructor
    · unfold Ma
      nlinarith [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11,
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11]
    · unfold Ma
      nlinarith [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11,
        n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11]
  have habs' := abs_le.mp habs
  linarith [habs'.1, habs'.2, hS]

/-- H4: `1/2 ≤ D_a(q) ≤ 1` on `0 ≤ q ≤ 3/(2a)`. -/
theorem Da_bounds (a q : ℝ) (ha : 100 ≤ a) (hq0 : 0 ≤ q) (hq : q ≤ 3/(2*a)) :
    1/2 ≤ Da a q ∧ Da a q ≤ 1 := by
  have hqle : q ≤ 3/200 := by
    have h : 3/(2*a) ≤ 3/200 := by
      rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 2*a) (by norm_num : (0:ℝ) < 200)]
      nlinarith
    linarith
  have h1 : 0 ≤ 1 - q := by linarith
  have h2 : 0 ≤ 1 - q^2 := by nlinarith [hq0, hqle]
  have h3 : 0 ≤ 1 - q^3 := by nlinarith [hq0, hqle]
  constructor
  · have e1 : 1 - 3/200 ≤ 1 - q := by linarith
    have e2 : 1 - 3/200 ≤ 1 - q^2 := by nlinarith [hq0, hqle]
    have e3 : 1 - 3/200 ≤ 1 - q^3 := by nlinarith [hq0, hqle]
    have h01 : (0:ℝ) ≤ 1 - 3/200 := by norm_num
    have hm1 : (1-3/200)*(1-3/200) ≤ (1-q)*(1-q^2) := mul_le_mul e1 e2 h01 h1
    have hm2 : (1-3/200)*(1-3/200)*(1-3/200) ≤ (1-q)*(1-q^2)*(1-q^3) :=
      mul_le_mul hm1 e3 h01 (by positivity)
    have hnum : (1/2:ℝ) ≤ (1-3/200)^3 := by norm_num
    unfold Da
    calc (1/2:ℝ) ≤ (1-3/200)^3 := hnum
      _ = (1-3/200)*(1-3/200)*(1-3/200) := by ring
      _ ≤ _ := hm2
  · have e1 : 1 - q ≤ 1 := by linarith
    have e2 : 1 - q^2 ≤ 1 := by nlinarith [sq_nonneg q]
    have e3 : 1 - q^3 ≤ 1 := by nlinarith [pow_nonneg hq0 3]
    have hm1 : (1-q)*(1-q^2) ≤ 1*1 := mul_le_mul e1 e2 (by positivity) (by linarith)
    have hm2 : (1-q)*(1-q^2)*(1-q^3) ≤ 1*1*1 :=
      mul_le_mul hm1 e3 (by positivity) (by norm_num)
    unfold Da
    calc (1-q)*(1-q^2)*(1-q^3) ≤ 1*1*1 := hm2
      _ = 1 := by ring

/-- H4: `tR a q 4 ≤ 1314/a¹²` on `0 ≤ q ≤ 3/(2a)`. -/
theorem t4_bound (a q : ℝ) (ha : 100 ≤ a) (hq0 : 0 ≤ q) (hq : q ≤ 3/(2*a)) :
    tR a q 4 ≤ 1314/a^12 := by
  have ha0 : 0 < a := by linarith
  have hqle : q ≤ 3/200 := by
    have h : 3/(2*a) ≤ 3/200 := by
      rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 2*a) (by norm_num : (0:ℝ) < 200)]
      nlinarith
    linarith
  have hp1 : (∏ k ∈ Finset.range 1, (1 - q * q^k)) = 1 - q := by
    simp [Finset.prod_range_one]
  have hp2 : (∏ k ∈ Finset.range 2, (1 - q * q^k)) = (1-q)*(1-q^2) := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]; ring
  have hp3 : (∏ k ∈ Finset.range 3, (1 - q * q^k)) = (1-q)*(1-q^2)*(1-q^3) := by
    rw [Finset.prod_range_succ, hp2]; ring
  have hp4 : (∏ k ∈ Finset.range 4, (1 - q * q^k)) = (1-q)*(1-q^2)*(1-q^3)*(1-q^4) := by
    rw [Finset.prod_range_succ, hp3]; ring
  have hprod : (1/2:ℝ) ≤ ∏ k ∈ Finset.range 4, (1 - q * q^k) := by
    rw [hp4]
    have e1 : 1 - 3/200 ≤ 1 - q := by linarith
    have e2 : 1 - 3/200 ≤ 1 - q^2 := by nlinarith [hq0, hqle]
    have e3 : 1 - 3/200 ≤ 1 - q^3 := by nlinarith [hq0, hqle]
    have e4 : 1 - 3/200 ≤ 1 - q^4 := by nlinarith [hq0, hqle]
    have h01 : (0:ℝ) ≤ 1 - 3/200 := by norm_num
    have hm1 : (1-3/200)*(1-3/200) ≤ (1-q)*(1-q^2) := mul_le_mul e1 e2 h01 (by linarith)
    have hm2 : (1-3/200)*(1-3/200)*(1-3/200) ≤ (1-q)*(1-q^2)*(1-q^3) :=
      mul_le_mul hm1 e3 h01 (by positivity)
    have hm3 : (1-3/200)*(1-3/200)*(1-3/200)*(1-3/200)
        ≤ (1-q)*(1-q^2)*(1-q^3)*(1-q^4) := mul_le_mul hm2 e4 h01 (by positivity)
    have hnum : (1/2:ℝ) ≤ (1-3/200)^4 := by norm_num
    calc (1/2:ℝ) ≤ (1-3/200)^4 := hnum
      _ = (1-3/200)*(1-3/200)*(1-3/200)*(1-3/200) := by ring
      _ ≤ _ := hm3
  have hnum : a^4 * q^16 ≤ (3/2)^16 / a^12 := by
    have h1 : a^4 * q^16 = (a*q)^4 * q^12 := by
      rw [show 16 = 4 + 12 by norm_num, pow_add]; ring
    rw [h1]
    have haq : a*q ≤ 3/2 := by
      have h := mul_le_mul_of_nonneg_left hq (le_of_lt ha0)
      have h' : a * (3/(2*a)) = 3/2 := by field_simp
      linarith
    have h2 : (a*q)^4 * q^12 ≤ (3/2)^4 * (3/(2*a))^12 := by
      apply mul_le_mul
      · exact pow_le_pow_left₀ (mul_nonneg (le_of_lt ha0) hq0) haq 4
      · exact pow_le_pow_left₀ hq0 hq 12
      · positivity
      · positivity
    have h3 : (3/2:ℝ)^4 * (3/(2*a))^12 = (3/2)^16 / a^12 := by ring
    linarith
  calc tR a q 4 = a^4 * q^16 / ∏ k ∈ Finset.range 4, (1 - q * q^k) := by simp [tR]
    _ ≤ a^4 * q^16 / (1/2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ) < 1/2) hprod
    _ = 2 * (a^4 * q^16) := by ring
    _ ≤ 2 * ((3/2)^16 / a^12) := by gcongr
    _ ≤ 1314/a^12 := by
        rw [show 2 * ((3/2)^16 / a^12) = (2*(3/2)^16) / a^12 by ring]
        apply div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Summability of the positive numerator terms. -/
theorem tR_summable (a q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ => tR a q n) := by
  have hqC : ‖(q:ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
    exact hq1
  have hsumC : Summable (fun n : ℕ => ((tR a q n : ℝ) : ℂ)) := by
    have h := Entry_1_6_1.squareTerm_summable (a:ℂ) (q:ℂ) hqC
    refine h.congr (fun n => ?_)
    rw [Entry_1_6_1.squareTerm, RNotes.finiteQPoch_eq_prod_range, tR]
    push_cast <;> ring
  exact Complex.summable_ofReal.mp hsumC

/-- Antitonicity of the positive numerator terms. -/
theorem tR_anti (a q : ℝ) (ha : 100 ≤ a) (hq0 : 0 ≤ q) (hq : q ≤ 3/(2*a)) :
    ∀ i : ℕ, tR a q (i+2) ≤ tR a q (i+1) := by
  have ha0 : 0 < a := by linarith
  have hq1 : q < 1 := by
    have h : 3/(2*a) < 1 := by
      rw [div_lt_one (by positivity : (0:ℝ) < 2*a)]
      linarith
    linarith
  have hqle : q ≤ 3/200 := by
    have h : 3/(2*a) ≤ 3/200 := by
      rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 2*a) (by norm_num : (0:ℝ) < 200)]
      nlinarith
    linarith
  have hxk_lt : ∀ k : ℕ, q * q^k < 1 := by
    intro k
    rw [← pow_succ']
    exact pow_lt_one₀ hq0 hq1 (by omega)
  intro i
  have hP : 0 < ∏ k ∈ Finset.range (i+1), (1 - q * q^k) := by
    apply Finset.prod_pos
    intro k hk
    linarith [hxk_lt k]
  have hfac : 0 < 1 - q * q^(i+1) := by linarith [hxk_lt (i+1)]
  have haq : a*q ≤ 3/2 := by
    have h := mul_le_mul_of_nonneg_left hq (le_of_lt ha0)
    have h' : a * (3/(2*a)) = 3/2 := by field_simp
    linarith
  have hkey : a * q^(2*i+3) + q^(i+2) ≤ 1 := by
    have h1 : a * q^(2*i+3) ≤ a * q^3 := by
      apply mul_le_mul_of_nonneg_left
      · exact pow_le_pow_of_le_one hq0 hq1.le (by omega : 3 ≤ 2*i+3)
      · linarith
    have h2 : q^(i+2) ≤ q^2 := pow_le_pow_of_le_one hq0 hq1.le (by omega : 2 ≤ i+2)
    have h3 : a * q^3 ≤ (3/2) * (3/200)^2 := by
      rw [show a * q^3 = (a*q)*q^2 by ring]
      exact mul_le_mul haq (pow_le_pow_left₀ hq0 hqle 2) (by positivity) (by norm_num)
    have h4 : q^2 ≤ (3/200)^2 := pow_le_pow_left₀ hq0 hqle 2
    nlinarith [h1, h2, h3, h4]
  have hstep : a^(i+1+1) * q^((i+1+1)^2) * (∏ k ∈ Finset.range (i+1), (1 - q * q^k))
      = a^(i+1) * q^((i+1)^2) * (∏ k ∈ Finset.range (i+1), (1 - q * q^k)) * (a * q^(2*i+3)) := by
    have e1 : (i+1+1)^2 = (i+1)^2 + (2*i+3) := by ring
    rw [e1, pow_add q ((i+1)^2) (2*i+3), pow_succ a (i+1)]
    ring
  have hbase : 0 ≤ a^(i+1) * q^((i+1)^2) * (∏ k ∈ Finset.range (i+1), (1 - q * q^k)) :=
    mul_nonneg (mul_nonneg (pow_nonneg ha0.le _) (pow_nonneg hq0 _)) hP.le
  have hle : a * q^(2*i+3) ≤ 1 - q * q^(i+1) := by
    have hqq : q * q^(i+1) = q^(i+2) := by ring
    rw [hqq]; linarith [hkey]
  show tR a q (i+1+1) ≤ tR a q (i+1)
  unfold tR
  rw [Finset.prod_range_succ, div_le_div_iff₀ (mul_pos hP hfac) hP, hstep]
  calc a^(i+1) * q^((i+1)^2) * (∏ k ∈ Finset.range (i+1), (1 - q * q^k)) * (a * q^(2*i+3))
      ≤ a^(i+1) * q^((i+1)^2) * (∏ k ∈ Finset.range (i+1), (1 - q * q^k))
          * (1 - q * q^(i+1)) := mul_le_mul_of_nonneg_left hle hbase
    _ = _ := by ring

/-- Summability of the positive denominator terms. -/
theorem sR_summable (a q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ => sR a q n) := by
  have hqC : ‖(q:ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
    exact hq1
  have hsumC : Summable (fun n : ℕ => ((sR a q n : ℝ) : ℂ)) := by
    have h := Entry_1_6_1.squareTerm_summable ((a:ℂ)*(q:ℂ)) (q:ℂ) hqC
    refine h.congr (fun n => ?_)
    have he : n * (n+1) = n + n^2 := by ring
    rw [Entry_1_6_1.squareTerm, RNotes.finiteQPoch_eq_prod_range, sR, he, pow_add]
    push_cast <;> ring
  exact Complex.summable_ofReal.mp hsumC

/-- Antitonicity of the positive denominator terms. -/
theorem sR_anti (a q : ℝ) (ha : 100 ≤ a) (hq0 : 0 ≤ q) (hq : q ≤ 3/(2*a)) :
    ∀ n : ℕ, sR a q (n+1) ≤ sR a q n := by
  have ha0 : 0 < a := by linarith
  have hq1 : q < 1 := by
    have h : 3/(2*a) < 1 := by
      rw [div_lt_one (by positivity : (0:ℝ) < 2*a)]
      linarith
    linarith
  have hqle : q ≤ 3/200 := by
    have h : 3/(2*a) ≤ 3/200 := by
      rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 2*a) (by norm_num : (0:ℝ) < 200)]
      nlinarith
    linarith
  have hxk_lt : ∀ k : ℕ, q * q^k < 1 := by
    intro k
    rw [← pow_succ']
    exact pow_lt_one₀ hq0 hq1 (by omega)
  intro n
  have hP : 0 < ∏ k ∈ Finset.range n, (1 - q * q^k) := by
    apply Finset.prod_pos
    intro k hk
    linarith [hxk_lt k]
  have hfac : 0 < 1 - q * q^n := by linarith [hxk_lt n]
  have haq : a*q ≤ 3/2 := by
    have h := mul_le_mul_of_nonneg_left hq (le_of_lt ha0)
    have h' : a * (3/(2*a)) = 3/2 := by field_simp
    linarith
  have hkey : a * q^(2*n+2) + q^(n+1) ≤ 1 := by
    have h1 : a * q^(2*n+2) ≤ a * q^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1.le (by omega : 2 ≤ 2*n+2)) ha0.le
    have h2 : q^(n+1) ≤ q :=
      (pow_le_pow_of_le_one hq0 hq1.le (by omega : 1 ≤ n+1)).trans_eq (pow_one q)
    have h3 : a * q^2 ≤ (3/2) * (3/200) := by
      rw [show a * q^2 = (a*q)*q by ring]
      exact mul_le_mul haq hqle hq0 (by norm_num)
    nlinarith [h1, h2, h3, hqle]
  have hstep : a^(n+1) * q^((n+1)*(n+1+1)) * (∏ k ∈ Finset.range n, (1 - q * q^k))
      = a^n * q^(n*(n+1)) * (∏ k ∈ Finset.range n, (1 - q * q^k)) * (a * q^(2*n+2)) := by
    have e1 : (n+1)*(n+1+1) = n*(n+1) + (2*n+2) := by ring
    rw [e1, pow_add q (n*(n+1)) (2*n+2), pow_succ a n]
    ring
  have hbase : 0 ≤ a^n * q^(n*(n+1)) * (∏ k ∈ Finset.range n, (1 - q * q^k)) :=
    mul_nonneg (mul_nonneg (pow_nonneg ha0.le _) (pow_nonneg hq0 _)) hP.le
  have hle : a * q^(2*n+2) ≤ 1 - q * q^n := by
    have hqq : q * q^n = q^(n+1) := by ring
    rw [hqq]; linarith [hkey]
  unfold sR
  rw [Finset.prod_range_succ, div_le_div_iff₀ (mul_pos hP hfac) hP, hstep]
  calc a^n * q^(n*(n+1)) * (∏ k ∈ Finset.range n, (1 - q * q^k)) * (a * q^(2*n+2))
      ≤ a^n * q^(n*(n+1)) * (∏ k ∈ Finset.range n, (1 - q * q^k)) * (1 - q * q^n) :=
        mul_le_mul_of_nonneg_left hle hbase
    _ = _ := by ring

/-- `40000/a⁸ ≤ 1/(2a)` for `a ≥ 100`. -/
theorem C_bound (a : ℝ) (ha : 100 ≤ a) : 40000/a^8 ≤ 1/(2*a) := by
  have ha0 : 0 < a := by linarith
  have h7 : (80000:ℝ) ≤ a^7 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) ha 7
    norm_num at h ⊢
    linarith
  rw [div_le_div_iff₀ (pow_pos ha0 8) (by positivity : (0:ℝ) < 2*a)]
  nlinarith [mul_le_mul_of_nonneg_right h7 (le_of_lt ha0)]

/-- The lower bracket endpoint is positive. -/
theorem lo_pos (a : ℝ) (ha : 100 ≤ a) : 0 < ch6ApproxF a - 40000/a^8 := by
  have ha0 : 0 < a := by linarith
  have hf := (f_bounds a ha).1
  have hC := C_bound a ha
  have h2 : 1/(2*a) < 1/(a+1) := by
    rw [div_lt_div_iff₀ (by positivity : (0:ℝ) < 2*a) (by linarith : (0:ℝ) < a+1)]
    linarith
  linarith

/-- The upper bracket endpoint is below one. -/
theorem hi_lt_one (a : ℝ) (ha : 100 ≤ a) : ch6ApproxF a + 40000/a^8 < 1 := by
  have ha0 : 0 < a := by linarith
  have hf := (f_bounds a ha).2
  have hC := C_bound a ha
  have hsum : 1/a + 1/(2*a) = 3/(2*a) := by ring
  have h2 : 3/(2*a) < 1 := by
    rw [div_lt_one (by positivity : (0:ℝ) < 2*a)]
    linarith
  linarith

/-- H5: `rrNumR a` is positive on `(0, f - C/a⁸]`. -/
theorem rrNumR_pos (a q : ℝ) (ha : 100 ≤ a) (hq0 : 0 < q)
    (hql : q ≤ ch6ApproxF a - 40000/a^8) : 0 < rrNumR a q := by
  have ha0 : 0 < a := by linarith
  have hf := f_bounds a ha
  have hC : 0 < 40000/a^8 := by positivity
  have hqle : q ≤ 3/(2*a) := by
    have hsum : 1/a + 1/(2*a) = 3/(2*a) := by ring
    have hCb := C_bound a ha
    linarith [hf.2, hCb, hsum, hql]
  have hq1 : q < 1 := by
    have h : 3/(2*a) < 1 := by
      rw [div_lt_one (by positivity : (0:ℝ) < 2*a)]
      linarith
    linarith
  have hq0le : 0 ≤ q := le_of_lt hq0
  have hD := Da_bounds a q ha hq0le hqle
  have hM := Ma_bound a q ha hq0le hqle
  have hR := Ra_bound a q ha hq0le hqle
  have hEeq : Ea a q = (ch6ApproxF a - q) * ((a-1) + (2*a+1)*(q + ch6ApproxF a)) := by
    have h := Ea_sub a q
    rw [Ea_f a ha, sub_zero] at h
    exact h
  have hEpos : 0 < Ea a q := by
    rw [hEeq]
    apply mul_pos
    · linarith
    · have hf1 := hf.1
      nlinarith [hq0le, hf1, ha]
  have hEge : 20000/a^7 ≤ Ea a q := by
    rw [hEeq]
    have hB : a/2 ≤ (a-1) + (2*a+1)*(q + ch6ApproxF a) := by
      have hf1 := hf.1
      nlinarith [hq0le, hf1, ha]
    have hqf : 40000/a^8 ≤ ch6ApproxF a - q := by linarith
    have hmul := mul_le_mul hqf hB (by positivity : (0:ℝ) ≤ a/2) (by linarith)
    have heq : (40000/a^8) * (a/2) = 20000/a^7 := by
      rw [show (40000/a^8) * (a/2) = (40000*a)/(2*a^8) by ring]
      rw [div_eq_div_iff (by positivity : (2:ℝ)*a^8 ≠ 0) (by positivity : a^7 ≠ 0)]
      ring
    linarith
  have hPi : 0 < Pi_a a q := by
    rw [Pi_eq]
    have hE2 : 10000/a^7 ≤ Ea a q * Ma a q := by
      have hmul := mul_le_mul hEge hM (by positivity : (0:ℝ) ≤ 1/2) (le_of_lt hEpos)
      have heq : (20000/a^7) * (1/2) = 10000/a^7 := by ring
      linarith
    have hRge : -(4600/a^7) ≤ Ra a q :=
      le_trans (neg_le_neg hR) (neg_abs_le _)
    have h5400 : (0:ℝ) < 5400/a^7 := by positivity
    have h10000 : (10000:ℝ)/a^7 = 5400/a^7 + 4600/a^7 := by ring
    rw [h10000] at hE2
    linarith
  have hN3pos : 0 < 1 - tR a q 1 + tR a q 2 - tR a q 3 := by
    have hDpos : 0 < Da a q := lt_of_lt_of_le (by norm_num) hD.1
    have hND := N3_mul_D a q hq0le hq1
    have hN3eq : 1 - tR a q 1 + tR a q 2 - tR a q 3 = Pi_a a q / Da a q := by
      rw [eq_div_iff hDpos.ne']
      exact hND
    rw [hN3eq]
    exact div_pos hPi hDpos
  have hanti := tR_anti a q ha hq0le hqle
  have hsum := tR_summable a q hq0le hq1
  have hb := (ch6_rr_alternating_num a q hanti hsum 1).1
  have hN3le : 1 - tR a q 1 + tR a q 2 - tR a q 3 ≤ rrNumR a q := by
    have hsum3 : (∑ i ∈ Finset.range 3, (-1:ℝ)^i * tR a q (i+1))
        = tR a q 1 - tR a q 2 + tR a q 3 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      ring_nf
    rw [hsum3] at hb
    linarith
  linarith

/-- H6: `rrNumR a` is negative at `f + C/a⁸`. -/
theorem rrNumR_neg (a : ℝ) (ha : 100 ≤ a) :
    rrNumR a (ch6ApproxF a + 40000/a^8) < 0 := by
  set q : ℝ := ch6ApproxF a + 40000/a^8 with hqdef
  have ha0 : 0 < a := by linarith
  have hf := f_bounds a ha
  have hC := C_bound a ha
  have hqle : q ≤ 3/(2*a) := by
    have hsum : 1/a + 1/(2*a) = 3/(2*a) := by ring
    rw [hqdef]
    linarith [hf.2, hC, hsum]
  have hq0le : 0 ≤ q := by
    rw [hqdef]
    have hf1 := hf.1
    have hCpos : 0 < 40000/a^8 := by positivity
    have hf1pos : (0:ℝ) < 1/(a+1) := by positivity
    linarith
  have hq1 : q < 1 := by
    have h : 3/(2*a) < 1 := by
      rw [div_lt_one (by positivity : (0:ℝ) < 2*a)]
      linarith
    linarith [hqle, h]
  have hD := Da_bounds a q ha hq0le hqle
  have hM := Ma_bound a q ha hq0le hqle
  have hR := Ra_bound a q ha hq0le hqle
  have ht4 := t4_bound a q ha hq0le hqle
  have hEeq : Ea a q = (ch6ApproxF a - q) * ((a-1) + (2*a+1)*(q + ch6ApproxF a)) := by
    have h := Ea_sub a q
    rw [Ea_f a ha, sub_zero] at h
    exact h
  have hqf : ch6ApproxF a - q = -40000/a^8 := by rw [hqdef]; ring
  have hE : Ea a q ≤ -20000/a^7 := by
    rw [hEeq, hqf]
    have hB : a/2 ≤ (a-1) + (2*a+1)*(q + ch6ApproxF a) := by
      have hf1 : (a+1)⁻¹ ≤ ch6ApproxF a := by simpa [one_div] using hf.1
      have h2a1 : (0:ℝ) ≤ 2*a+1 := by linarith
      have h1 : (2*a+1)/(a+1) ≤ (2*a+1)*ch6ApproxF a := mul_le_mul_of_nonneg_left hf1 h2a1
      have h2 : (1:ℝ) ≤ (2*a+1)/(a+1) := by
        rw [le_div_iff₀ (by linarith : (0:ℝ) < a+1)]
        linarith
      have h3 : 0 ≤ (2*a+1)*q := mul_nonneg h2a1 hq0le
      nlinarith [h1, h2, h3, ha]
    have hnonpos : (-40000:ℝ)/a^8 ≤ 0 := by
      rw [neg_div]
      exact neg_nonpos.mpr (by positivity : (0:ℝ) ≤ 40000/a^8)
    have hmul : (-40000/a^8) * ((a-1) + (2*a+1)*(q + ch6ApproxF a))
        ≤ (-40000/a^8) * (a/2) := mul_le_mul_of_nonpos_left hB hnonpos
    have heq : (-40000/a^8) * (a/2) = -20000/a^7 := by
      rw [show (-40000/a^8) * (a/2) = (-40000*a)/(2*a^8) by ring]
      rw [div_eq_div_iff (by positivity : (2:ℝ)*a^8 ≠ 0) (by positivity : a^7 ≠ 0)]
      ring
    calc (-40000/a^8) * ((a-1) + (2*a+1)*(q + ch6ApproxF a))
        ≤ (-40000/a^8) * (a/2) := hmul
      _ = -20000/a^7 := heq
  have hPi : Pi_a a q ≤ -5400/a^7 := by
    rw [Pi_eq]
    have hE2 : Ea a q * Ma a q ≤ -10000/a^7 := by
      have h1 : Ea a q * Ma a q ≤ (-20000/a^7) * Ma a q :=
        mul_le_mul_of_nonneg_right hE (by linarith [hM])
      have hnonpos : (-20000:ℝ)/a^7 ≤ 0 := by
        rw [neg_div]
        exact neg_nonpos.mpr (by positivity : (0:ℝ) ≤ 20000/a^7)
      have h2 : (-20000/a^7) * Ma a q ≤ (-20000/a^7) * (1/2) :=
        mul_le_mul_of_nonpos_left hM hnonpos
      have heq : (-20000/a^7) * (1/2) = -10000/a^7 := by ring
      linarith
    have hRle : Ra a q ≤ 4600/a^7 := le_trans (le_abs_self _) hR
    have : (-10000:ℝ)/a^7 + 4600/a^7 = -5400/a^7 := by ring
    linarith
  have hDpos : 0 < Da a q := lt_of_lt_of_le (by norm_num) hD.1
  have hND := N3_mul_D a q hq0le hq1
  have hN3eq : 1 - tR a q 1 + tR a q 2 - tR a q 3 = Pi_a a q / Da a q := by
    rw [eq_div_iff hDpos.ne']
    exact hND
  have hPineg : Pi_a a q < 0 := by
    have h5400 : (0:ℝ) < 5400/a^7 := by positivity
    have hneg : (-5400:ℝ)/a^7 < 0 := by
      rw [show (-5400:ℝ)/a^7 = -(5400/a^7) by ring]
      linarith
    linarith
  have hdivle : Pi_a a q / Da a q ≤ Pi_a a q := by
    have hprod : 0 ≤ Pi_a a q * (Da a q - 1) :=
      mul_nonneg_of_nonpos_of_nonpos (le_of_lt hPineg) (sub_nonpos.mpr hD.2)
    rw [div_le_iff₀ hDpos]
    nlinarith
  have hN3le : 1 - tR a q 1 + tR a q 2 - tR a q 3 ≤ -5400/a^7 := by
    rw [hN3eq]
    exact le_trans hdivle hPi
  have hanti := tR_anti a q ha hq0le hqle
  have hsum := tR_summable a q hq0le hq1
  have hb := (ch6_rr_alternating_num a q hanti hsum 2).2
  have hupper : rrNumR a q ≤ (1 - tR a q 1 + tR a q 2 - tR a q 3) + tR a q 4 := by
    have hsum4 : (∑ i ∈ Finset.range 4, (-1:ℝ)^i * tR a q (i+1))
        = tR a q 1 - tR a q 2 + tR a q 3 - tR a q 4 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      ring_nf
    rw [hsum4] at hb
    linarith
  have hfin : -5400/a^7 + 1314/a^12 < 0 := by
    have h5 : (100:ℝ)^5 ≤ a^5 := pow_le_pow_left₀ (by norm_num) ha 5
    have hkey : (1314:ℝ) < 5400 * a^5 := by nlinarith
    have hlt : 1314/a^12 < 5400/a^7 := by
      rw [div_lt_div_iff₀ (pow_pos ha0 12) (pow_pos ha0 7)]
      have hkey' := mul_lt_mul_of_pos_right hkey (pow_pos ha0 7)
      nlinarith [hkey']
    have hneg : (-5400:ℝ)/a^7 = -(5400/a^7) := by ring
    rw [hneg]
    linarith
  linarith [hupper, hN3le, ht4, hfin]

/-- H7: `rrDenR a` is nonzero on `[0, 3/(2a)]`. -/
theorem rrDenR_ne (a q : ℝ) (ha : 100 ≤ a) (hq0 : 0 ≤ q) (hq : q ≤ 3/(2*a)) :
    rrDenR a q ≠ 0 := by
  have ha0 : 0 < a := by linarith
  have hqle : q ≤ 3/200 := by
    have h : 3/(2*a) ≤ 3/200 := by
      rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 2*a) (by norm_num : (0:ℝ) < 200)]
      nlinarith
    linarith
  have hq1 : q < 1 := by
    have h : 3/(2*a) < 1 := by
      rw [div_lt_one (by positivity : (0:ℝ) < 2*a)]
      linarith
    linarith
  have hanti := sR_anti a q ha hq0 hq
  have hsum := sR_summable a q hq0 hq1
  have hb := ch6_rr_alternating_den a q hanti hsum
  have hs1 : sR a q 1 = a*q^2/(1-q) := by
    simp only [sR]
    rw [Finset.prod_range_one]
    field_simp
  have hb' : 1 - a*q^2/(1-q) ≤ rrDenR a q := by simpa [hs1] using hb
  have haq : a*q ≤ 3/2 := by
    have h := mul_le_mul_of_nonneg_left hq (le_of_lt ha0)
    have h' : a * (3/(2*a)) = 3/2 := by field_simp
    linarith
  have hbound : a*q^2/(1-q) ≤ 450/19700 := by
    have h1 : a*q^2 ≤ (3/2)*(3/200) := by
      rw [show a*q^2 = (a*q)*q by ring]
      exact mul_le_mul haq hqle hq0 (by norm_num)
    have h2 : 1/(1-q) ≤ 200/197 := by
      rw [div_le_div_iff₀ (by linarith : (0:ℝ) < 1-q) (by norm_num : (0:ℝ) < 197)]
      linarith
    have h3 : a*q^2/(1-q) = (a*q^2) * (1/(1-q)) := by ring
    rw [h3]
    have hm := mul_le_mul h1 h2 (by positivity : (0:ℝ) ≤ 1/(1-q)) (by norm_num : (0:ℝ) ≤ (3/2)*(3/200))
    have heq : (3/2)*(3/200)*(200/197) = 450/19700 := by norm_num
    linarith
  have hgt : (1/2:ℝ) ≤ rrDenR a q := by linarith
  linarith

/-- H8: continuity on the bracket. -/
theorem continuousOn_bracket (a : ℝ) (ha : 100 ≤ a) :
    ContinuousOn (rrNumR a)
      (Set.Icc (ch6ApproxF a - 40000/a^8) (ch6ApproxF a + 40000/a^8)) := by
  have ha0 : 0 < a := by linarith
  have hf := f_bounds a ha
  have hC := C_bound a ha
  have hρ0 : 0 < 3/(2*a) := by positivity
  have hρ1 : 3/(2*a) < 1 := by
    rw [div_lt_one (by positivity : (0:ℝ) < 2*a)]
    linarith
  have hratio : a * (3/(2*a))^2 < 1 - 3/(2*a) := by
    set ρ : ℝ := 3/(2*a) with hρdef
    have hx : a * ρ = 3/2 := by rw [hρdef]; field_simp
    have hstep : a * ρ^2 = (3/2) * ρ := by
      rw [show a * ρ^2 = (a*ρ)*ρ by ring, hx]
    rw [hstep]
    have hρlt : ρ < 2/5 := by
      rw [hρdef, div_lt_iff₀ (by positivity : (0:ℝ) < 2*a)]
      linarith
    have hsum : (3/2:ℝ) * ρ + ρ = (5/2) * ρ := by ring
    nlinarith [hρlt, hsum]
  have hcont := continuousOn_rrNumR a (3/(2*a)) (le_of_lt ha0) hρ0 hρ1 hratio
  refine hcont.mono ?_
  intro x hx
  constructor
  · have h0 : 0 < ch6ApproxF a - 40000/a^8 := lo_pos a ha
    linarith [hx.1]
  · have hsum : 1/a + 1/(2*a) = 3/(2*a) := by ring
    linarith [hx.2, hf.2, hC, hsum]

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes RNotes.PartII.Chapter01
open Filter Topology
open scoped BigOperators Topology
/-- Entry 6.6.3 (algebraic approximation to q₀). -/
theorem RamanujanLostNotebook.PartI.entry_6_6_3_approximation  :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ a : ℝ, A ≤ a →
      ch6LeastZero a (ch6Zero a) ∧ |ch6Zero a - ch6ApproxF a| ≤ C / a ^ 8 := by
  refine ⟨100, 40000, by norm_num, by norm_num, ?_⟩
  intro a ha
  have h0 : 0 < ch6ApproxF a - 40000/a^8 := lo_pos a ha
  have hlt : ch6ApproxF a - 40000/a^8 < ch6ApproxF a + 40000/a^8 := by
    have hC : 0 < 40000/a^8 := by positivity
    linarith
  have h1 : ch6ApproxF a + 40000/a^8 < 1 := hi_lt_one a ha
  have hpos : ∀ x, 0 < x → x ≤ ch6ApproxF a - 40000/a^8 → 0 < rrNumR a x :=
    fun x hx hx' => rrNumR_pos a x ha hx hx'
  have hneg : rrNumR a (ch6ApproxF a + 40000/a^8) < 0 := rrNumR_neg a ha
  have hden : ∀ x ∈ Set.Icc (ch6ApproxF a - 40000/a^8) (ch6ApproxF a + 40000/a^8),
      rrDenR a x ≠ 0 := by
    intro x hx
    apply rrDenR_ne a x ha
    · linarith [hx.1, h0]
    · have hf := (f_bounds a ha).2
      have hC := C_bound a ha
      have hsum : 1/a + 1/(2*a) = 3/(2*a) := by ring
      linarith [hx.2, hf, hC, hsum]
  have hcont : ContinuousOn (rrNumR a)
      (Set.Icc (ch6ApproxF a - 40000/a^8) (ch6ApproxF a + 40000/a^8)) :=
    continuousOn_bracket a ha
  obtain ⟨r, hlor, hrhi, hleast, hzero⟩ :=
    ch6_leastZero_of_bracket a (ch6ApproxF a - 40000/a^8) (ch6ApproxF a + 40000/a^8)
      h0 hlt h1 hpos hneg hden hcont
  refine ⟨?_, ?_⟩
  · rwa [hzero]
  · rw [hzero]
    rw [abs_le]
    constructor <;> linarith

end


set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_6_2`

Title: Eleven terms of the least-zero asymptotics.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.6.2, p. 166, eq. (6.6.3).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open Filter Topology
open scoped BigOperators Topology

noncomputable section

/-- The coefficients of the 11-term expansion. -/
def zc (j : ℕ) : ℝ :=
  ([1, -1, 2, -6, 21, -79, 311, -1266, 5289, -22553, 97763] : List ℝ).getD j 0

private lemma zc_abs_sum : ∑ j ∈ Finset.range 11, |zc j| = 127292 := by
  have h0 : zc 0 = 1 := rfl; have h1 : zc 1 = -1 := rfl; have h2 : zc 2 = 2 := rfl
  have h3 : zc 3 = -6 := rfl; have h4 : zc 4 = 21 := rfl; have h5 : zc 5 = -79 := rfl
  have h6 : zc 6 = 311 := rfl; have h7 : zc 7 = -1266 := rfl; have h8 : zc 8 = 5289 := rfl
  have h9 : zc 9 = -22553 := rfl; have h10 : zc 10 = 97763 := rfl
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  norm_num

private lemma expansion_tail (a : ℝ) (ha : 1 ≤ a) (N : ℕ) (hN : N ≤ 11) :
    |ch6ZeroExpansion a 11 - ch6ZeroExpansion a N| ≤ 127292 / a ^ (N + 1) := by
  have ha0 : 0 < a := by linarith
  have hsplit : ch6ZeroExpansion a 11 - ch6ZeroExpansion a N
      = ∑ j ∈ Finset.Ico N 11, zc j / a ^ (j + 1) := by
    have h := Finset.sum_range_add_sum_Ico (fun j => zc j / a ^ (j + 1)) hN
    simp only [ch6ZeroExpansion, zc] at h ⊢
    linarith
  rw [hsplit]
  calc |∑ j ∈ Finset.Ico N 11, zc j / a ^ (j + 1)|
      ≤ ∑ j ∈ Finset.Ico N 11, |zc j / a ^ (j + 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Ico N 11, |zc j| / a ^ (N + 1) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_div, abs_of_pos (pow_pos ha0 _)]
        have hj' := (Finset.mem_Ico.mp hj).1
        exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos ha0 _)
          (pow_le_pow_right₀ ha (by omega))
    _ = (∑ j ∈ Finset.Ico N 11, |zc j|) / a ^ (N + 1) := by rw [Finset.sum_div]
    _ ≤ 127292 / a ^ (N + 1) := by
        apply div_le_div_of_nonneg_right _ (pow_pos ha0 _).le
        rw [← zc_abs_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
          (fun j _ _ => abs_nonneg _)

/-- Horner evaluation of a coefficient list (highest degree first). -/
private def horner : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, u => c + u * horner cs u

/-- `P(u) = ∑_{j<11} zc_j u^j`, so that `u · P(u) = ch6ZeroExpansion a 11` at `u = 1/a`. -/
private def P (u : ℝ) : ℝ :=
  horner [1, -1, 2, -6, 21, -79, 311, -1266, 5289, -22553, 97763] u

/-- The tail polynomial: `P(u) = 1 + u * Q(u)`. -/
private def Q (u : ℝ) : ℝ :=
  horner [-1, 2, -6, 21, -79, 311, -1266, 5289, -22553, 97763] u

private lemma P_eq_expansion (u : ℝ) :
    P u = ∑ j ∈ Finset.range 11, zc j * u^j := by
  have h0 : zc 0 = 1 := rfl; have h1 : zc 1 = -1 := rfl; have h2 : zc 2 = 2 := rfl
  have h3 : zc 3 = -6 := rfl; have h4 : zc 4 = 21 := rfl; have h5 : zc 5 = -79 := rfl
  have h6 : zc 6 = 311 := rfl; have h7 : zc 7 = -1266 := rfl; have h8 : zc 8 = 5289 := rfl
  have h9 : zc 9 = -22553 := rfl; have h10 : zc 10 = 97763 := rfl
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  simp only [P, horner]
  ring

private lemma P_eq_one_add (u : ℝ) : P u = 1 + u * Q u := by
  simp only [P, Q, horner]

private def hplusList : List ℝ :=
  [478924, 495571, 3456242, -16147798, 55117821, -175537646, 472369620, -694460008, -3272386105, 43260081164,
   -322767921295, 2033505674018, 4532437701783, 3483288245300, -17331628677045, 46960227738682, -188738483473099, 748725609820003, -2542714623731691, 6419020530514617,
   -1599376147720057, -135530117206734930, 1345119856001914093, 4797136373939687655, 4730669863159838147, -17295731866672357995, -2449335185293541961, -33476099973156206667, 312060058184032791188, -1496700187497322737569,
   5707401784694979617336, -17105935524983889261569, 22944077982310425153190, 210010296722008584014913, 1491219481406794457979779, 3357706054534124950930871, -19939303907073346197232124, -38427474854931399994327651, 39944951757304317548509691, 80020152406995520240450630,
   -658111673854155427310953224, 3132317925676521128797014423, -12655347594108632478145762994, 43446303484863052379072500872, -110371144142393934514174406337, 44613280314038267783077054960, 1906861246073722479715034234493, -17080422222141169456924643558044, -51681042878353038724796681041852, 39219325450143639568883733760697,
   28585808802382547688297025388363, -321402164063671711535468600790210, 1681408805199179162337640301467142, -7165588054918032466284122668315572, 24330136082120819294097196718787523, -51954582582349411559954669689015047, -71538725562838591708096836361015958, 1545910596602622407420029150756927303, -9560804345659289744791380063334857510, -39807843799081721567719329134184278553,
   13110457891091036031108284018055519991, 14862540680343388389727606301240528536, -113508338759580802089014015316939121142, 657666376934084478288723988847297108136, -3057490841163895799978448307304317401437, 10665369172981203944365274216536849608618, -20105004748869239904031688298173284711388, -63872017510589213004373461382997279524936, 836564074845113035615619241573613806541175, -3685782076685801933021855653113095783510318,
   -19594046531890967720587629486991855169739643, -3067531700722682817581886181721709662300403, 6561594588553476675867089518482931404552537, -20169089886439652383727108153307064451932506, 145956775737493802453046718648841601952787766, -802226169668863134378494799167809147281725650, 3113773896596275693910723058163092797635794039, -6523697678212372096782622896480921432575865906, -18023940871120785539142720818294419101783935091, 255628510849551490330686876797376676722383623689,
   -984635394105084265916236650466885585955077906209, -6000875784643916088404787167597895352859377399506, -4057556322585515425777094900611437284752743870429, 1406451904296542882529218529809112908204452044417, -672024669016637204457958519543357367263907549123, 11778931118410656825687306717697263555527511000000, -88374392098960831484156138083400793612000000000000, 407877873935516194318787159860044000000000000000000, -1073333871573787597379315418000000000000000000000000,
       -1336449107350894750686000000000000000000000000000000,
   32660198872588452000000000000000000000000000000000000, -141096750084000000000000000000000000000000000000000000, -879867000000000000000000000000000000000000000000000000, -1000000000000000000000000000000000000000000000000000000]

private def hminusList : List ℝ :=
  [2478924, -9504429, 27456242, -94147798, 343117821, -1273537646, 4806369620, -18378460008, 70807613895, -273417918836,
   1052850078705, -4020844325982, 17727251701783, -40974651754700, 136238861322955, -464483532261318, 1532761696526901, -5087314588179997, 16966685206268309, -56072140547485383,
   180673400404279943, -555454567512734930, 1566889191693914093, -4604257133912312345, -4875896230860161853, 31639752062575642005, -191426919803157541961, 1093996977120343793333, -5099674520104295208812, 21974401766471045262431,
   -91845342507291116382664, 377885909958784850738431, -1537403249290234766846810, 6194453538456607216014913, -24621964524096781024020221, 99299932979150822034930871, -380388651730424131915232124, 1458701591637138611727672349, -5635373810327388059973490309, 20987481592718968065736450630,
   -77272234771289203658988953224, 283599385560918205056617014423, -1038327730901724500503945762994, 3789153907493588775846556500872, -13769123038652088840889956406337, 49777225318056043685204159054960, -178869086505638855771443243765507, 638339050038263432558837380441956, -2259081444665277517979912815041852, 7970754621022374253105739569760697,
   -27519502625874010398490998520611637, 94784057413729339197417480643209790, -326268907129054085822861253200532858, 1120370459978591424772326265265684428, -3831121076383238178823533975917212477, 13028086616818516038015235736262984953, -44010509322268600323889192823283015958, 147560174051810567845970818110232927303, -490713238362927816275665783830068857510, 1617692625718772312403196309509331721447,
   -5297811656758560527842306213526864480009, 17091137046798945716434749196879568528536, -55279070053955726055862752763902061121142, 178702443264565189235787809258982349108136, -575279275380649859387500033194798287401437, 1839779347449459626183647452474798249608618, -5835554648900378740384758850488097716711388, 18336159182311412379152813395007270568475064, -57028268534839783882657516574678874401458825, 175501547226602154166830541809750357390489682,
   -534575856014366108107971808764006329937739643, 1615025094997273402388415013518084418041699597, -4822081121556926329449360762018793594211447463, 14523984517416991424848184534511195773616067494, -43643229230637358711065011751633922302751212234, 130018422497571830375760734778634047535982274350, -382676077979600412494134186430291570985052205961, 1110002665999316074737895003569154768883310134094, -3167059248118710758419089827212535517166215935091,
       8877339812472387570614123737898749935180815623689,
   -24441163530556405117808908234254326428680085906209, 66201034537747401534840525077904612743623954600494, -177264454629797060876802238671182514002201223870429, 469412027502569212822994960844143165693038348044417, -1281499763247037212116214749590466136352589651549123, 3463978570847496137111013716993581302452472489000000, -9148130127426092634970601679060632793612000000000000, 23390212971960363915723426420139956000000000000000000,
       -57314303470266627301907315418000000000000000000000000, 132762983106373222750686000000000000000000000000000000,
   -284838048343411548000000000000000000000000000000000000, 547050750084000000000000000000000000000000000000000000, -879867000000000000000000000000000000000000000000000000, 1000000000000000000000000000000000000000000000000000000]

/-- `Hplus(u)`, the Padé remainder for the upper endpoint. -/
private def Hplus (u : ℝ) : ℝ := horner hplusList u

/-- `Hminus(u)`, the Padé remainder for the lower endpoint. -/
private def Hminus (u : ℝ) : ℝ := horner hminusList u

private lemma horner_nonneg (cs : List ℝ) (hcs : ∀ c ∈ cs, 0 ≤ c) (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ horner cs u := by
  induction cs with
  | nil => simp [horner]
  | cons c cs ih =>
    simp only [horner]
    exact add_nonneg (hcs c (by simp)) (mul_nonneg hu (ih fun x hx => hcs x (by simp [hx])))


private lemma horner_mono (cs : List ℝ) (hcs : ∀ c ∈ cs, 0 ≤ c)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : horner cs u ≤ horner cs v := by
  induction cs with
  | nil => simp [horner]
  | cons c cs ih =>
    have hcs' : ∀ x ∈ cs, 0 ≤ x := fun x hx => hcs x (by simp [hx])
    simp only [horner]
    have h3 : u * horner cs u ≤ v * horner cs v :=
      mul_le_mul huv (ih hcs') (horner_nonneg cs hcs' u hu) (hu.trans huv)
    linarith


private lemma horner_abs_le (cs : List ℝ) (u : ℝ) (hu : 0 ≤ u) :
    |horner cs u| ≤ horner (cs.map fun c => |c|) u := by
  induction cs with
  | nil => simp [horner]
  | cons c cs ih =>
    simp only [horner, List.map_cons]
    calc |c + u * horner cs u| ≤ |c| + |u * horner cs u| := abs_add_le _ _
      _ = |c| + u * |horner cs u| := by rw [abs_mul, abs_of_nonneg hu]
      _ ≤ _ := add_le_add (le_refl |c|) (mul_le_mul_of_nonneg_left ih hu)


private lemma horner_abs_bound (cs : List ℝ) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1/100) :
    |horner cs u| ≤ horner (cs.map fun c => |c|) (1/100) :=
  (horner_abs_le cs u hu0).trans (horner_mono _ (by simp) hu0 hu1)

private lemma Q_bound (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1/100) : |Q u| ≤ 2 :=
  (horner_abs_bound _ u hu0 hu1).trans (by norm_num [horner])


private lemma Hplus_bound (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1/100) : |Hplus u| ≤ 500000 :=
  (horner_abs_bound hplusList u hu0 hu1).trans (by norm_num [hplusList, horner])


private lemma Hminus_bound (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1/100) : |Hminus u| ≤ 3000000 :=
  (horner_abs_bound hminusList u hu0 hu1).trans (by norm_num [hminusList, horner])


private lemma Pi_certificate_plus (u : ℝ) (hu : u ≠ 0) :
    Pi_a (1/u) (u * P u + 1000000 * u^12) = u^11 * (-1429527 + u * Hplus u) := by
  simp only [Pi_a, P, Hplus, hplusList, horner]
  field_simp <;> ring


private lemma Pi_certificate_minus (u : ℝ) (hu : u ≠ 0) :
    Pi_a (1/u) (u * P u - 1000000 * u^12) = u^11 * (570473 + u * Hminus u) := by
  simp only [Pi_a, P, Hminus, hminusList, horner]
  field_simp <;> ring


/-- The derivative of `Pi_a a` at `x`. -/
private def Pi_deriv (a x : ℝ) : ℝ :=
  (-(1-x^2)*(1-x^3) - 2*x*(1-x)*(1-x^3) - 3*x^2*(1-x)*(1-x^2))
  - a*((1-x^2)*(1-x^3) - 2*x^2*(1-x^3) - 3*x^3*(1-x^2))
  + a^2*(4*x^3*(1-x^3) - 3*x^6) - 9*a^3*x^8

private lemma hasDerivAt_Pi (a x : ℝ) :
    HasDerivAt (fun q => Pi_a a q) (Pi_deriv a x) x := by
  have hi : HasDerivAt (fun q : ℝ => q) 1 x := hasDerivAt_id' (x := x)
  have p2 : HasDerivAt (fun q : ℝ => q^2) (2*x) x := by
    simpa using hasDerivAt_pow 2 x
  have p3 : HasDerivAt (fun q : ℝ => q^3) (3*x^2) x := by
    simpa using hasDerivAt_pow 3 x
  have p4 : HasDerivAt (fun q : ℝ => q^4) (4*x^3) x := by
    simpa using hasDerivAt_pow 4 x
  have p9 : HasDerivAt (fun q : ℝ => q^9) (9*x^8) x := by
    simpa using hasDerivAt_pow 9 x
  have e1 : HasDerivAt (fun q : ℝ => 1 - q) (-1) x := hi.const_sub 1
  have e2 : HasDerivAt (fun q : ℝ => 1 - q^2) (-(2*x)) x := p2.const_sub 1
  have e3 : HasDerivAt (fun q : ℝ => 1 - q^3) (-(3*x^2)) x := p3.const_sub 1
  have H : HasDerivAt (fun q : ℝ => (1-q)*(1-q^2)*(1-q^3) - a*q*(1-q^2)*(1-q^3)
      + a^2*q^4*(1-q^3) - a^3*q^9) _ x :=
    ((((e1.mul e2).mul e3).sub (((hi.const_mul a).mul e2).mul e3)).add
      ((p4.const_mul (a^2)).mul e3)).sub (p9.const_mul (a^3))
  show HasDerivAt (fun q : ℝ => (1-q)*(1-q^2)*(1-q^3) - a*q*(1-q^2)*(1-q^3)
      + a^2*q^4*(1-q^3) - a^3*q^9) (Pi_deriv a x) x
  refine H.congr_deriv ?_
  simp only [Pi.mul_apply, Pi_deriv]
  ring

private lemma Pi_deriv_neg (a x : ℝ) (ha : 100 ≤ a) (hx0 : 0 ≤ x) (hx : x ≤ 3/(2*a)) :
    Pi_deriv a x ≤ -a/2 := by
  have ha0 : 0 < a := by linarith
  have hax : a * x ≤ 3/2 := by
    have h := mul_le_mul_of_nonneg_left hx ha0.le
    have h' : a * (3/(2*a)) = 3/2 := by field_simp
    linarith
  have hx1 : x ≤ 3/200 := by
    have h : 3/(2*a) ≤ 3/200 := by
      rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 2*a) (by norm_num : (0:ℝ) < 200)]
      nlinarith
    linarith
  have hx2 : x^2 ≤ 1/1000 := by nlinarith
  have hx3 : x^3 ≤ 1/1000 := by nlinarith [mul_le_mul hx2 hx1 hx0 (by norm_num)]
  have h1 : 0 ≤ 1 - x := by linarith
  have h2 : 0 ≤ 1 - x^2 := by linarith
  have h3 : 0 ≤ 1 - x^3 := by linarith
  have g1 : -(1-x^2)*(1-x^3) - 2*x*(1-x)*(1-x^3) - 3*x^2*(1-x)*(1-x^2) ≤ 0 := by
    nlinarith [mul_nonneg h2 h3, mul_nonneg (mul_nonneg hx0 h1) h3,
      mul_nonneg (mul_nonneg (sq_nonneg x) h1) h2]
  have hB : 9/10 ≤ (1-x^2)*(1-x^3) - 2*x^2*(1-x^3) - 3*x^3*(1-x^2) := by
    nlinarith [pow_nonneg hx0 5]
  have g2 := mul_le_mul_of_nonneg_left hB ha0.le
  have hax2 : (a*x)^2 ≤ 9/4 := by nlinarith [mul_nonneg ha0.le hx0]
  have g3' : (a*x)^2 * x ≤ 9/4 * (3/200) := mul_le_mul hax2 hx1 hx0 (by norm_num)
  have g3 : a^2*(4*x^3*(1-x^3) - 3*x^6) ≤ 1 := by
    nlinarith [g3', mul_nonneg (sq_nonneg a) (pow_nonneg hx0 6)]
  have g4 : 0 ≤ 9*a^3*x^8 := by positivity
  unfold Pi_deriv
  nlinarith [g1, g2, g3, g4]


private lemma Pi_anti (a x y : ℝ) (ha : 100 ≤ a) (hx0 : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 3/(2*a)) : Pi_a a y ≤ Pi_a a x := by
  have hanti : AntitoneOn (fun q => Pi_a a q) (Set.Icc 0 (3/(2*a))) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun q _ => (hasDerivAt_Pi a q).continuousAt.continuousWithinAt
    · exact fun q _ => (hasDerivAt_Pi a q).differentiableAt.differentiableWithinAt
    · intro q hq
      rw [interior_Icc] at hq
      rw [(hasDerivAt_Pi a q).deriv]
      have := Pi_deriv_neg a q ha hq.1.le hq.2.le
      linarith
  exact hanti ⟨hx0, hxy.trans hy⟩ ⟨hx0.trans hxy, hy⟩ hxy


private lemma expansion_eq (u : ℝ) : ch6ZeroExpansion (1/u) 11 = u * P u := by
  rw [P_eq_expansion, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show zc j / (1/u)^(j+1) = u * (zc j * u^j)
  rw [one_div_pow, div_div_eq_mul_div, div_one, pow_succ]; ring

/-- The 11-term expansion approximates `ch6Zero` to order `a⁻¹²`. -/
theorem zero_expansion11 : ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ a : ℝ, A ≤ a →
    |ch6Zero a - ch6ZeroExpansion a 11| ≤ C / a ^ 12 := by
  refine ⟨100, 1000000, by norm_num, by norm_num, fun a ha => ?_⟩
  have ha0 : 0 < a := by linarith
  obtain ⟨u, hu0, rfl⟩ : ∃ u : ℝ, 0 < u ∧ a = 1/u :=
    ⟨1/a, by positivity, (one_div_one_div a).symm⟩
  have hu1 : u ≤ 1/100 := by rw [le_div_iff₀ hu0] at ha; linarith
  have h32 : 3/(2*(1/u)) = 3*u/2 := by rw [mul_one_div, div_div_eq_mul_div]
  have hC : (1000000:ℝ)/(1/u)^12 = 1000000*u^12 := by
    rw [one_div_pow, div_div_eq_mul_div, div_one]
  have hQ := abs_le.mp (Q_bound u hu0.le hu1)
  have hQ1 := mul_le_mul_of_nonneg_left hQ.1 (sq_nonneg u)
  have hQ2 := mul_le_mul_of_nonneg_left hQ.2 (sq_nonneg u)
  have hx0 : u * P u = u + u^2 * Q u := by rw [P_eq_one_add]; ring
  have huu : u*u ≤ u*(1/100) := mul_le_mul_of_nonneg_left hu1 hu0.le
  have hδ : 1000000*u^12 ≤ u^2 := by
    have k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0.le hu1 10) (sq_nonneg u)
    nlinarith [k, sq_nonneg u]
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = u * P u - 1000000*u^12 := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = u * P u + 1000000*u^12 := ⟨_, rfl⟩
  have hu12 : 0 < u^12 := by positivity
  have hlo0 : 0 < lo := by rw [hlo, hx0]; nlinarith
  have hlohi : lo < hi := by rw [hlo, hhi]; linarith
  have hhi32 : hi ≤ 3/(2*(1/u)) := by rw [h32, hhi, hx0]; nlinarith
  have hlo32 : lo ≤ 3/(2*(1/u)) := by linarith
  have hhi1 : hi < 1 := by linarith [h32]
  have hPlo : 0 < Pi_a (1/u) lo := by
    rw [hlo, Pi_certificate_minus u hu0.ne']
    have k := mul_le_mul_of_nonneg_left (abs_le.mp (Hminus_bound u hu0.le hu1)).1 hu0.le
    exact mul_pos (pow_pos hu0 11) (by nlinarith)
  have hPhi : Pi_a (1/u) hi ≤ -(1000000*u^11) := by
    rw [hhi, Pi_certificate_plus u hu0.ne']
    have k := mul_le_mul_of_nonneg_left (abs_le.mp (Hplus_bound u hu0.le hu1)).2 hu0.le
    have : -1429527 + u * Hplus u ≤ -1000000 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (pow_nonneg hu0.le 11)]
  have hpos : ∀ q, 0 < q → q ≤ lo → 0 < rrNumR (1/u) q := by
    intro q hq0 hql
    have hq32 : q ≤ 3/(2*(1/u)) := by linarith
    have hq1 : q < 1 := by linarith
    have hPi : 0 < Pi_a (1/u) q := lt_of_lt_of_le hPlo (Pi_anti (1/u) q lo ha hq0.le hql hlo32)
    have hD := Da_bounds (1/u) q ha hq0.le hq32
    have hDpos : 0 < Da (1/u) q := by linarith [hD.1]
    have hN3 : 1 - tR (1/u) q 1 + tR (1/u) q 2 - tR (1/u) q 3 = Pi_a (1/u) q / Da (1/u) q := by
      rw [eq_div_iff hDpos.ne']; exact N3_mul_D (1/u) q hq0.le hq1
    have hb := (ch6_rr_alternating_num (1/u) q (tR_anti (1/u) q ha hq0.le hq32)
      (tR_summable (1/u) q hq0.le hq1) 1).1
    have hsum3 : (∑ i ∈ Finset.range 3, (-1:ℝ)^i * tR (1/u) q (i+1))
        = tR (1/u) q 1 - tR (1/u) q 2 + tR (1/u) q 3 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero]
      ring_nf
    rw [hsum3] at hb
    have := div_pos hPi hDpos
    linarith
  have hneg : rrNumR (1/u) hi < 0 := by
    have hhi0 : 0 ≤ hi := by linarith
    have hD := Da_bounds (1/u) hi ha hhi0 hhi32
    have hDpos : 0 < Da (1/u) hi := by linarith [hD.1]
    have hN3 : 1 - tR (1/u) hi 1 + tR (1/u) hi 2 - tR (1/u) hi 3
        = Pi_a (1/u) hi / Da (1/u) hi := by
      rw [eq_div_iff hDpos.ne']; exact N3_mul_D (1/u) hi hhi0 hhi1
    have hPneg : Pi_a (1/u) hi < 0 := by nlinarith [pow_pos hu0 11]
    have hdivle : Pi_a (1/u) hi / Da (1/u) hi ≤ Pi_a (1/u) hi := by
      rw [div_le_iff₀ hDpos]
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hPneg.le (sub_nonpos.mpr hD.2)]
    have hb := (ch6_rr_alternating_num (1/u) hi (tR_anti (1/u) hi ha hhi0 hhi32)
      (tR_summable (1/u) hi hhi0 hhi1) 2).2
    have hsum4 : (∑ i ∈ Finset.range 4, (-1:ℝ)^i * tR (1/u) hi (i+1))
        = tR (1/u) hi 1 - tR (1/u) hi 2 + tR (1/u) hi 3 - tR (1/u) hi 4 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]
      ring_nf
    rw [hsum4] at hb
    have ht4 := t4_bound (1/u) hi ha hhi0 hhi32
    rw [one_div_pow, div_div_eq_mul_div, div_one] at ht4
    have k := mul_le_mul_of_nonneg_left hu1 (pow_nonneg hu0.le 11)
    nlinarith [pow_pos hu0 11]
  have hden : ∀ x ∈ Set.Icc lo hi, rrDenR (1/u) x ≠ 0 := fun x hx =>
    rrDenR_ne (1/u) x ha (by linarith [hx.1]) (by linarith [hx.2])
  have hcont : ContinuousOn (rrNumR (1/u)) (Set.Icc lo hi) := by
    have hratio : (1/u) * (3*u/2)^2 < 1 - 3*u/2 := by
      have e : (1/u) * (3*u/2)^2 = 9*u/4 := by field_simp; ring
      rw [e]; linarith
    refine (continuousOn_rrNumR (1/u) (3*u/2) (by positivity) (by positivity)
      (by linarith) hratio).mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2, h32]⟩
  obtain ⟨r, hlor, hrhi, -, hz⟩ :=
    ch6_leastZero_of_bracket (1/u) lo hi hlo0 hlohi hhi1 hpos hneg hden hcont
  rw [hz, expansion_eq, hC, abs_le]
  constructor <;> linarith

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter Topology
open scoped BigOperators Topology
theorem solution  :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ a : ℝ, A ≤ a →
      ch6LeastZero a (ch6Zero a) ∧ ∀ N : ℕ, 1 ≤ N → N ≤ 11 →
        |ch6Zero a - ch6ZeroExpansion a N| ≤ C / a ^ (N + 1) := by
  obtain ⟨A0, C0, hA0, hC0, hmain0⟩ := entry_6_6_3_approximation
  obtain ⟨A4, C4, hA4, hC4, hS⟩ := zero_expansion11
  refine ⟨max A0 A4, C4 + 127292, le_trans hA0 (le_max_left _ _), by linarith, ?_⟩
  intro a ha
  have ha0' : A0 ≤ a := le_trans (le_max_left _ _) ha
  have ha4 : A4 ≤ a := le_trans (le_max_right _ _) ha
  have ha1 : 1 ≤ a := le_trans hA0 ha0'
  have hapos : 0 < a := by linarith
  refine ⟨(hmain0 a ha0').1, fun N hN1 hN11 => ?_⟩
  have h11 := hS a ha4
  have htail := expansion_tail a ha1 N hN11
  have hpow : C4 / a ^ 12 ≤ C4 / a ^ (N + 1) :=
    div_le_div_of_nonneg_left hC4.le (pow_pos hapos _) (pow_le_pow_right₀ ha1 (by omega))
  have htri := abs_sub_le (ch6Zero a) (ch6ZeroExpansion a 11) (ch6ZeroExpansion a N)
  rw [add_div]; linarith
