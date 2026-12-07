-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_2_5_1_d
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:13:53.421745+00:00
-- url     : https://prove2.me/submissions/2d544c65-c356-4563-b833-094e1422934d

import Definitions.hex_38.hex_df.Def_RamanujanLostNotebook_PartI_ch02_ch02Branch1
import Definitions.hex_a2.hex_e0.Def_RamanujanLostNotebook_PartI_ch02_ch02S1
import Definitions.hex_44.hex_7f.Def_RamanujanLostNotebook_PartI_ch02_ch02T1
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1
import Mathlib
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_64.hex_42.Def_RNotes_PartII_Chapter01_Entry_1_4_9
import Definitions.hex_a9.hex_64.Def_RNotes_PartII_Chapter01_Entry_1_7_13
import Definitions.hex_3f.hex_5a.Def_RNotes_PartI_Chapter11_Entry_11_3_2_Proof

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_2_5_1_d`

Title: Real quadratic branch for the theta ratio.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.5.1, p. 76.
Follows from: only in part, from `RNotes.PartI.Chapter02.Entry_2_5_1.part04_of_le`. Entry 2.5.1(iv): rnote `part04_of_le` proves s1^2 = part04Rhs (t1 q) exactly on 0<q<=exp(-pi*sqrt(2/5)), where the node's sign ch02Branch1 q is +1. For q above the cutoff (sign -1) rnote has no theorem (it only refutes the printed + sign: `not_part04LiteralStatement`). Confidence high for the lower range, none for the upper range.
Difference: domain/branch: the node covers all 0<q<1 with sign `ch02Branch1 q` (+1 for q <= exp(-pi*sqrt(2/5)), -1 beyond); rnote `part04_of_le` proves only the range q <= exp(-pi*sqrt(2/5)) (the `+` root); the `-` branch for q above the cutoff is NOT covered by rnote
Difference: node `t`, `s` are real parts of the complex `ch02T1`/`ch02S1` at `log q`, built from `thetaChi`/`thetaPhi` and `Complex.exp (log q / 6)`; rnote `t1 q = q^(1/6) * chi (-q) / chi (-q^5)`, `s1 q = phi (-q) / phi (-q^5)` are real products (needs `Complex.exp (log q / 6) = q ^ (1/6)` and the series/product identification of phi)
Difference: rnote right-hand side `part04Rhs t = 1/2 * ((1 + t^6) + sqrt ((1 + t^6)^2 - 20 t^6))`; node writes `((1 + t^6) + ch02Branch1 q * sqrt (...)) / 2`
Difference: extra conjuncts in the node: `thetaPhi (...) ≠ 0`, `thetaChi (...) ≠ 0`, `0 ≤ (1 + t^6)^2 - 20 t^6` (rnote proves the discriminant equals `(2 s1^2 - 1 - t1^6)^2` only in the private lemma `part04_discriminant251`)
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.Entry_2_5_1

private theorem e251d_chi (x : ℝ) (hx : |x| < 1) :
    thetaChi (-(x : ℂ)) = (chi (-x) : ℂ) := by
  have hx2 : |x ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hx (by decide)
  unfold thetaChi
  rw [neg_neg, neg_sq, ← Complex.ofReal_pow, chi_neg]
  exact (RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast x (x ^ 2) hx2).symm

private theorem e251d_phi (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    thetaPhi (-(x : ℂ)) = (phi (-x) : ℂ) := by
  have hxabs : |x| < 1 := by
    simpa only [abs_of_pos hx0] using hx1
  have hxc : ‖(x : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hxabs
  have hseries :
      thetaPhi (-(x : ℂ)) =
        RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg (x : ℂ) := by
    calc
      thetaPhi (-(x : ℂ)) = RNotes.PartI.Chapter11.phi (-(x : ℂ)) := by
        unfold thetaPhi RNotes.PartI.Chapter11.phi
        apply tsum_congr
        intro n
        have hn : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
          push_cast
          exact sq_abs n
        rw [← zpow_natCast, hn]
      _ = _ := by
        rw [RNotes.PartI.Chapter11.Entry_11_3_2_Proof.phi_eq_theta]
        rfl
  have hprod :=
    RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg_eq_product_quotient
      (x : ℂ) hxc
  have hnum := RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast x x hxabs
  have hden0 :=
    RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast (-x) x hxabs
  have hden : (qPochR (-x) x : ℂ) =
      RNotes.qPochhammerInfinity (-(x : ℂ)) (x : ℂ) := by
    simpa only [Complex.ofReal_neg] using hden0
  rw [hseries, hprod]
  change RNotes.qPochhammerInfinity (x : ℂ) (x : ℂ) /
      RNotes.qPochhammerInfinity (-(x : ℂ)) (x : ℂ) =
        (phi (-x) : ℂ)
  have hnum' : (qPochR x x : ℂ) =
      RNotes.qPochhammerInfinity (x : ℂ) (x : ℂ) := by
    simpa only [RNotes.PartI.Chapter03.poch] using hnum
  rw [← hnum', ← hden]
  simp only [phi, neg_neg, Complex.ofReal_div]

private theorem e251d_transport (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (ch02T1 ((Real.log q : ℝ) : ℂ)).re = t1 q ∧
    (ch02S1 ((Real.log q : ℝ) : ℂ)).re = s1 q ∧
    thetaPhi (-Complex.exp (5 * ((Real.log q : ℝ) : ℂ))) ≠ 0 ∧
    thetaChi (-Complex.exp (5 * ((Real.log q : ℝ) : ℂ))) ≠ 0 := by
  have hq5 : 0 < q ^ 5 := pow_pos hq0 _
  have hq51 : q ^ 5 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hqabs : |q| < 1 := by
    simpa only [abs_of_pos hq0] using hq1
  have hq5abs : |q ^ 5| < 1 := by
    simpa only [abs_of_pos hq5] using hq51
  have hq5abs2 : |(q ^ 5) ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hq5abs (by decide)
  have hchi5 : 0 < chi (-(q ^ 5)) := by
    rw [chi_neg]
    exact qPochR_pos _ _ hq5abs hq5abs2
  have hphi5 : 0 < phi (-(q ^ 5)) := by
    unfold phi
    simp only [neg_neg]
    apply div_pos
    · exact qPochR_pos _ _ hq5abs hq5abs
    · exact qPochR_pos _ _ (by simpa only [abs_neg] using hq5abs) hq5abs
  have hr : Real.exp (Real.log q / 6) = q ^ ((1 : ℝ) / 6) := by
    rw [Real.rpow_def_of_pos hq0]
    congr 1
    ring
  have h5 : Real.exp (5 * Real.log q) = q ^ 5 := by
    calc
      _ = (Real.exp (Real.log q)) ^ 5 := by
        simpa only [Nat.cast_ofNat] using Real.exp_nat_mul (Real.log q) 5
      _ = _ := by rw [Real.exp_log hq0]
  have hrC : Complex.exp (((Real.log q : ℝ) : ℂ) / 6) =
      ((q ^ ((1 : ℝ) / 6) : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_ofNat] using
      congrArg (fun x : ℝ => (x : ℂ)) hr
  have hqC : Complex.exp ((Real.log q : ℝ) : ℂ) = (q : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hq0]
  have h5C : Complex.exp (5 * ((Real.log q : ℝ) : ℂ)) =
      ((q ^ 5 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      congrArg (fun x : ℝ => (x : ℂ)) h5
  have hT : ch02T1 ((Real.log q : ℝ) : ℂ) = (t1 q : ℂ) := by
    unfold ch02T1 t1
    rw [hrC, hqC, h5C, e251d_chi q hqabs,
      e251d_chi (q ^ 5) hq5abs,
      ← Complex.ofReal_mul, ← Complex.ofReal_div]
  have hS : ch02S1 ((Real.log q : ℝ) : ℂ) = (s1 q : ℂ) := by
    unfold ch02S1 s1
    rw [hqC, h5C, e251d_phi q hq0 hq1,
      e251d_phi (q ^ 5) hq5 hq51, ← Complex.ofReal_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Complex.ofReal_re] using congrArg Complex.re hT
  · simpa only [Complex.ofReal_re] using congrArg Complex.re hS
  · rw [h5C, e251d_phi (q ^ 5) hq5 hq51]
    exact_mod_cast hphi5.ne'
  · rw [h5C, e251d_chi (q ^ 5) hq5abs]
    exact_mod_cast hchi5.ne'

private theorem e251d_branch (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ (1 + t1 q ^ 6) ^ 2 - 20 * t1 q ^ 6 ∧
    s1 q ^ 2 =
      ((1 + t1 q ^ 6) +
        ch02Branch1 q *
          Real.sqrt ((1 + t1 q ^ 6) ^ 2 - 20 * t1 q ^ 6)) / 2 := by
  let S : ℝ := s1 q ^ 2
  let T : ℝ := t1 q ^ 6
  let d : ℝ := 2 * S - 1 - T
  have hs : 0 < S := pow_pos (s1_pos251 q hq0 hq1) 2
  have ht : 0 ≤ T := pow_nonneg (t1_pos251 q hq0 hq1).le 6
  have hQ := part04_quartic q hq0 hq1
  have hD : (1 + T) ^ 2 - 20 * T = d ^ 2 := by
    dsimp only [T, S, d]
    linear_combination -4 * hQ
  have hd0 : 0 ≤ (1 + T) ^ 2 - 20 * T := by
    rw [hD]
    positivity
  have hSfour : S ^ 2 = J251 q * T := by
    dsimp only [S, T]
    rw [show (s1 q ^ 2) ^ 2 = s1 q ^ 4 by ring]
    exact s_four251 q hq0 hq1
  have he : S * d = s1 q ^ 4 - 5 * T := by
    dsimp only [S, d, T]
    linear_combination hQ
  have hmul : S * d = (J251 q - 5) * T := by
    calc
      S * d = s1 q ^ 4 - 5 * T := he
      _ = S ^ 2 - 5 * T := by dsimp only [S]; ring
      _ = (J251 q - 5) * T := by rw [hSfour]; ring
  have hroot :
      d = ch02Branch1 q * Real.sqrt ((1 + T) ^ 2 - 20 * T) := by
    by_cases hcase : q ≤ cutoff251
    · have hJ : 5 ≤ J251 q := J251_ge_at_cutoff q hq0 hcase
      have hnonneg : 0 ≤ S * d := by
        rw [hmul]
        exact mul_nonneg (sub_nonneg.mpr hJ) ht
      have hsign : 0 ≤ d :=
        nonneg_of_mul_nonneg_right hnonneg hs
      have hcase' :
          q ≤ Real.exp (-Real.pi * Real.sqrt (2 / 5 : ℝ)) := hcase
      rw [ch02Branch1, if_pos hcase', one_mul]
      rw [hD, Real.sqrt_sq_eq_abs, abs_of_nonneg hsign]
    · have hJ : J251 q ≤ 5 := by
        have hanti := J251_anti
          cutoff251_pos cutoff251_lt_one
          hq0 hq1 (le_of_lt (lt_of_not_ge hcase))
        rw [J251_cutoff] at hanti
        exact hanti
      have hnonpos : S * d ≤ 0 := by
        rw [hmul]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hJ) ht
      have hsign : d ≤ 0 := by
        have hneg : 0 ≤ S * (-d) := by
          nlinarith only [hnonpos]
        exact neg_nonneg.mp (nonneg_of_mul_nonneg_right hneg hs)
      have hcase' :
          ¬q ≤ Real.exp (-Real.pi * Real.sqrt (2 / 5 : ℝ)) := hcase
      rw [ch02Branch1, if_neg hcase', neg_one_mul]
      rw [hD, Real.sqrt_sq_eq_abs, abs_of_nonpos hsign]
      ring
  refine ⟨hd0, ?_⟩
  change S = ((1 + T) + ch02Branch1 q *
    Real.sqrt ((1 + T) ^ 2 - 20 * T)) / 2
  rw [← hroot]
  dsimp [d]
  ring

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.Entry_2_5_1
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    let t : ℝ := (ch02T1 (((Real.log q : ℝ) : ℂ))).re;
    let s : ℝ := (ch02S1 (((Real.log q : ℝ) : ℂ))).re;
    (thetaPhi ((-Complex.exp ((5 * ((Real.log q : ℝ) : ℂ)))))) ≠ 0 ∧
    (thetaChi ((-Complex.exp ((5 * ((Real.log q : ℝ) : ℂ)))))) ≠ 0 ∧
    0 ≤ ((((1 + (t ^ 6)) ^ 2) - (20 * (t ^ 6)))) ∧
    (s ^ 2) =
      (((1 + (t ^ 6)) + (ch02Branch1 (q) * Real.sqrt ((((1 + (t ^ 6)) ^ 2) - (20 * (t ^ 6)))))) / 2) := by
  dsimp only
  obtain ⟨hT, hS, hphi5, hchi5⟩ := e251d_transport q hq0 hq1
  obtain ⟨hdisc, hbranch⟩ := e251d_branch q hq0 hq1
  rw [hT, hS]
  exact ⟨hphi5, hchi5, hdisc, hbranch⟩
