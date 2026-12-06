-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_2_11
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:10:37.609503+00:00
-- url     : https://prove2.me/submissions/3675a023-f33f-4560-b4ea-b659a7d13645

import Definitions.hex_76.hex_c5.Def_RamanujanLostNotebook_PartI_ch17_ch17EtaQuotient
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_1e.Def_RNotes_PartI_Chapter17_Entry_17_2_11
import Mathlib
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
import Definitions.hex_d0.hex_74.Def_RNotes_PartI_Chapter02_RRQuinticProduct

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_2_11`

Title: Numbered duplicate of Entry 17.2.4.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.2.11, p. 383.
Follows from: theorem `RNotes.PartI.Chapter17.Entry_17_2_11.entry_17_2_11` (module `RNotes.PartI.Chapter17.Entry_17_2_11`), which proves statement `RNotes.PartI.Chapter17.e17211` of `RNotes.PartI.Chapter17.Statements` for all real parameters. Here u = set3u q 5 and v = set3v q 5 (prefactor exponents (5-1)/24 = 1/6 and 5*(5-1)/24 = 5/6).
Difference: variable and domain. The node is stated for complex w with Re w < 0 (q = exp w); the rnote statement is for real q with 0 < q < 1 only, i.e. real negative w = Real.log q. The node for non-real w needs an extra analytic-continuation step (both sides holomorphic in w on Re w < 0, Euler products nonvanishing there, identity theorem) that rnote does not provide.
Difference: definitions. ch17EtaQuotient w a b c = eulerF (exp (a w)) / (exp (c w) * eulerF (exp (b w))) with complex eulerF q = qPochInf q q; rnote uses f q = (qPochhammerInfinity q q).re and real rpow q ^ c. For real w = Real.log q these are the same Euler product (real-valued at real arguments) and exp (c w) = q ^ c, so u and v are the complex casts of rnote's real u and v (unchecked in Lean).
Difference: none in the equation itself (same polynomial identity in u and v).
Difference: none from the node entry_17_2_4 either. Its u, v (set1u q, set1v q 5) are the same functions, so the node is the same statement as entry_17_2_4 and also follows from `RNotes.PartI.Chapter17.Entry_17_2_4.entry_17_2_4` (statement e17204).
-/
namespace RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter01.Entry_1_3_1_Products
  (U U_ne_zero reciprocal_identity norm_power_lt_one)
open RNotes.PartI.Chapter02.RRQuinticProduct (rr_quintic_product_mul_pow)

private theorem entry17211_euler_bridge (q : ℂ) :
    eulerF q = RNotes.eulerFunction q := rfl

private theorem entry17211_inverse_poly (z : ℂ) (hz : z ≠ 0) :
    1 / z ^ 5 - z ^ 5 - 11 =
      (1 / z - 1 - z) ^ 5 + 5 * (1 / z - 1 - z) ^ 4 +
        15 * (1 / z - 1 - z) ^ 3 + 25 * (1 / z - 1 - z) ^ 2 +
        25 * (1 / z - 1 - z) := by
  field_simp [hz] <;> ring

private theorem entry17211_ratio_poly (q : ℂ)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    let p := RNotes.eulerFunction q / (q * RNotes.eulerFunction (q ^ 25))
    RNotes.eulerFunction (q ^ 5) ^ 6 /
      (q ^ 5 * RNotes.eulerFunction (q ^ 25) ^ 6) =
        p ^ 5 + 5 * p ^ 4 + 15 * p ^ 3 + 25 * p ^ 2 + 25 * p := by
  let p := RNotes.eulerFunction q / (q * RNotes.eulerFunction (q ^ 25))
  change RNotes.eulerFunction (q ^ 5) ^ 6 /
      (q ^ 5 * RNotes.eulerFunction (q ^ 25) ^ 6) =
        p ^ 5 + 5 * p ^ 4 + 15 * p ^ 3 + 25 * p ^ 2 + 25 * p
  have he25 : RNotes.eulerFunction (q ^ 25) ≠ 0 :=
    RNotes.eulerPochhammerInfinity_ne_zero (q ^ 25)
      (norm_power_lt_one q hq 25 (by decide))
  have hU : U (q ^ 5) ≠ 0 :=
    U_ne_zero _ (norm_power_lt_one q hq 5 (by decide))
  let z := q * U (q ^ 5)
  have hz : z ≠ 0 := mul_ne_zero hq0 hU
  have hrec := reciprocal_identity q hq
  have hp : p = 1 / z - 1 - z := by
    dsimp only [p]
    rw [hrec]
    dsimp only [z]
    field_simp [hq0, hU, he25] <;> ring
  have hquint := rr_quintic_product_mul_pow q hq hq0
  change 1 / z ^ 5 - z ^ 5 =
    11 + RNotes.eulerFunction (q ^ 5) ^ 6 /
      (q ^ 5 * RNotes.eulerFunction (q ^ 25) ^ 6) at hquint
  have hpoly := entry17211_inverse_poly z hz
  rw [← hp] at hpoly
  calc
    _ = 1 / z ^ 5 - z ^ 5 - 11 := by rw [hquint]; ring
    _ = _ := hpoly

private theorem entry17211_scalar (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : v ^ 6 = (u * v) ^ 5 + 5 * (u * v) ^ 4 + 15 * (u * v) ^ 3 +
      25 * (u * v) ^ 2 + 25 * (u * v)) :
    (u * v) ^ 2 + (5 / (u * v)) ^ 2 +
      5 * (u * v + 5 / (u * v)) + 15 = (v / u) ^ 3 := by
  apply mul_right_cancel₀ (pow_ne_zero 3 (mul_ne_zero hu hv))
  calc
    _ = (u * v) ^ 5 + 5 * (u * v) ^ 4 + 15 * (u * v) ^ 3 +
        25 * (u * v) ^ 2 + 25 * (u * v) := by
      field_simp [hu, hv] <;> ring
    _ = v ^ 6 := h.symm
    _ = _ := by field_simp [hu, hv] <;> ring

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter01.Entry_1_3_1_Products
  (U U_ne_zero reciprocal_identity norm_power_lt_one)
open RNotes.PartI.Chapter02.RRQuinticProduct (rr_quintic_product_mul_pow)
theorem solution (w : ℂ) (hw : w.re < 0) :
    let u : ℂ := ch17EtaQuotient w 1 5 (1 / 6)
    let v : ℂ := ch17EtaQuotient w 5 25 (5 / 6)
    (((u * v) ^ 2) + ((5 / (u * v)) ^ 2) +
      5 * ((u * v) + (5 / (u * v))) + 15) = ((v / u) ^ 3) := by
  let q : ℂ := Complex.exp w
  let r : ℂ := Complex.exp ((1 / 6 : ℂ) * w)
  let s : ℂ := Complex.exp ((5 / 6 : ℂ) * w)
  let u : ℂ := ch17EtaQuotient w 1 5 (1 / 6)
  let v : ℂ := ch17EtaQuotient w 5 25 (5 / 6)
  change (u * v) ^ 2 + (5 / (u * v)) ^ 2 +
      5 * (u * v + 5 / (u * v)) + 15 = (v / u) ^ 3
  have hq : ‖q‖ < 1 := by
    dsimp only [q]
    rw [Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr hw
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have h5 : ‖q ^ 5‖ < 1 := norm_power_lt_one q hq 5 (by decide)
  have h25 : ‖q ^ 25‖ < 1 := norm_power_lt_one q hq 25 (by decide)
  have he1 : RNotes.eulerFunction q ≠ 0 :=
    RNotes.eulerPochhammerInfinity_ne_zero q hq
  have he5 : RNotes.eulerFunction (q ^ 5) ≠ 0 :=
    RNotes.eulerPochhammerInfinity_ne_zero (q ^ 5) h5
  have he25 : RNotes.eulerFunction (q ^ 25) ≠ 0 :=
    RNotes.eulerPochhammerInfinity_ne_zero (q ^ 25) h25
  have hr0 : r ≠ 0 := Complex.exp_ne_zero _
  have hs0 : s ≠ 0 := Complex.exp_ne_zero _
  have hpow5 : Complex.exp (5 * w) = q ^ 5 := by
    exact Complex.exp_nat_mul w 5
  have hpow25 : Complex.exp (25 * w) = q ^ 25 := by
    exact Complex.exp_nat_mul w 25
  have hu : u = RNotes.eulerFunction q / (r * RNotes.eulerFunction (q ^ 5)) := by
    simp only [u, ch17EtaQuotient, entry17211_euler_bridge,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      one_mul, hpow5, r, q]
  have hv : v = RNotes.eulerFunction (q ^ 5) / (s * RNotes.eulerFunction (q ^ 25)) := by
    simp only [v, ch17EtaQuotient, entry17211_euler_bridge,
      Complex.ofReal_div, Complex.ofReal_ofNat, hpow5, hpow25, s]
  have hu0 : u ≠ 0 := by
    rw [hu]
    exact div_ne_zero he1 (mul_ne_zero hr0 he5)
  have hv0 : v ≠ 0 := by
    rw [hv]
    exact div_ne_zero he5 (mul_ne_zero hs0 he25)
  have hrs : r * s = q := by
    dsimp only [r, s, q]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hs6 : s ^ 6 = q ^ 5 := by
    calc
      s ^ 6 = Complex.exp ((6 : ℂ) * ((5 / 6 : ℂ) * w)) := by
        dsimp only [s]
        exact (Complex.exp_nat_mul ((5 / 6 : ℂ) * w) 6).symm
      _ = Complex.exp (5 * w) := by congr 1; ring
      _ = q ^ 5 := hpow5
  have huv : u * v =
      RNotes.eulerFunction q / (q * RNotes.eulerFunction (q ^ 25)) := by
    rw [hu, hv]
    calc
      _ = RNotes.eulerFunction q /
          ((r * s) * RNotes.eulerFunction (q ^ 25)) := by
        field_simp [hr0, hs0, he5, he25] <;> ring
      _ = _ := by rw [hrs]
  have hv6 : v ^ 6 = RNotes.eulerFunction (q ^ 5) ^ 6 /
      (q ^ 5 * RNotes.eulerFunction (q ^ 25) ^ 6) := by
    rw [hv, div_pow, mul_pow, hs6]
  have h := entry17211_ratio_poly q hq hq0
  change RNotes.eulerFunction (q ^ 5) ^ 6 /
      (q ^ 5 * RNotes.eulerFunction (q ^ 25) ^ 6) =
      (RNotes.eulerFunction q / (q * RNotes.eulerFunction (q ^ 25))) ^ 5 +
      5 * (RNotes.eulerFunction q / (q * RNotes.eulerFunction (q ^ 25))) ^ 4 +
      15 * (RNotes.eulerFunction q / (q * RNotes.eulerFunction (q ^ 25))) ^ 3 +
      25 * (RNotes.eulerFunction q / (q * RNotes.eulerFunction (q ^ 25))) ^ 2 +
      25 * (RNotes.eulerFunction q / (q * RNotes.eulerFunction (q ^ 25))) at h
  rw [← hv6, ← huv] at h
  exact entry17211_scalar u v hu0 hv0 h
