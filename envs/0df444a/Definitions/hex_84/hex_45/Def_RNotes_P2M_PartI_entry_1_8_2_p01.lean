-- Prove2me | Definitions.hex_84.hex_45.Def_RNotes_P2M_PartI_entry_1_8_2_p01
-- name    : RNotes_P2M_PartI_entry_1_8_2_p01
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-11T01:44:30.2137+00:00
-- url     : https://prove2.me/theorems/8445de7c-f9fa-5280-852c-fda3d52bdf68
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_8_2_p01
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_8_2_p01` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_8_2_p01 of the rnote repository at latest.

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Mathlib
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1
import Definitions.hex_a0.hex_91.Def_RNotes_PartI_Chapter02_T1RRAlgebra
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_64.hex_42.Def_RNotes_PartII_Chapter01_Entry_1_4_9
import Definitions.hex_3f.hex_5a.Def_RNotes_PartI_Chapter11_Entry_11_3_2_Proof

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_8_2_p01`

Title: Theta ratio in k 1.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.8.2, p. 35, eq. (i).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.T1RRAnalytic

private lemma e182_exp_log_nat (q : ℝ) (hq : 0 < q) (n : ℕ) :
    Complex.exp ((n:ℂ)*(Real.log q:ℂ)) = (q:ℂ)^n := by
  rw [Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log hq]

lemma e182_R_bridge (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ch1R (Real.log q:ℂ) = (R q:ℂ) := by
  have hroot : Complex.exp ((Real.log q:ℂ)/5) =
      ((q^((1:ℝ)/5):ℝ):ℂ) := by
    rw [Real.rpow_def_of_pos h0, Complex.ofReal_exp]
    push_cast
    congr 1 <;> ring
  have hbase : Complex.exp (Real.log q:ℂ) = (q:ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log h0]
  have h5 : |q^5| < 1 := abs_pow_lt q h0 h1 5 (by decide)
  have he5 : Complex.exp (5*(Real.log q:ℂ)) = (q:ℂ)^5 := by
    simpa using (e182_exp_log_nat q h0 5)
  have he4 : Complex.exp (4*(Real.log q:ℂ)) = (q:ℂ)^4 := by
    simpa using (e182_exp_log_nat q h0 4)
  have he2 : Complex.exp (2*(Real.log q:ℂ)) = (q:ℂ)^2 := by
    simpa using (e182_exp_log_nat q h0 2)
  have he3 : Complex.exp (3*(Real.log q:ℂ)) = (q:ℂ)^3 := by
    simpa using (e182_exp_log_nat q h0 3)
  unfold ch1R
  rw [hroot,hbase,he5,he4,he2,he3]
  rw [R_product q h0 h1]
  unfold unit
  simp only [Complex.ofReal_mul,Complex.ofReal_div]
  rw [poch_cast q (q^5) h5,poch_cast (q^4) (q^5) h5,
    poch_cast (q^2) (q^5) h5,poch_cast (q^3) (q^5) h5]
  simp only [Complex.ofReal_pow]
  unfold qPochInf RNotes.qPochhammerInfinity RNotes.qPochhammerFactor
  ring


theorem e182_phi (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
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



theorem e182_k_bridge (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ch1R (Real.log q : ℂ) *
        (ch1R (2 * (Real.log q : ℂ))) ^ 2 =
      (RNotes.PartI.Chapter02.T1RRAnalytic.k q : ℂ) := by
  have hq20 : 0 < q ^ 2 := pow_pos h0 _
  have hq21 : q ^ 2 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  have hlog : (Real.log (q ^ 2) : ℂ) = 2 * (Real.log q : ℂ) := by
    rw [Real.log_pow]
    push_cast
    ring
  have hR2 := e182_R_bridge (q ^ 2) hq20 hq21
  rw [hlog] at hR2
  rw [e182_R_bridge q h0 h1, hR2]
  unfold RNotes.PartI.Chapter02.T1RRAnalytic.k
  push_cast
  rfl

theorem e182_s_ratio (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    RNotes.PartI.Chapter02.Entry_2_5_1.s1 q ^ 2 =
      (1 - 4 * RNotes.PartI.Chapter02.T1RRAnalytic.k q -
         RNotes.PartI.Chapter02.T1RRAnalytic.k q ^ 2) /
        (1 - RNotes.PartI.Chapter02.T1RRAnalytic.k q ^ 2) := by
  let k : ℝ := RNotes.PartI.Chapter02.T1RRAnalytic.k q
  let s : ℝ := RNotes.PartI.Chapter02.Entry_2_5_1.s1 q
  let t : ℝ := RNotes.PartI.Chapter02.Entry_2_5_1.t1 q
  let U : ℝ := k * ((1 - k) / (1 + k)) ^ 2
  let V : ℝ := k ^ 2 / ((1 - k) / (1 + k))
  let P : ℝ := s / t
  let Q : ℝ := s / t ^ 2
  have hk : 0 < k := RNotes.PartI.Chapter02.T1RRAnalytic.k_pos q h0 h1
  have hk1 : k < 1 := RNotes.PartI.Chapter02.T1RRAnalytic.k_lt_one q h0 h1
  have ht : 0 < t := RNotes.PartI.Chapter02.Entry_2_5_1.t1_pos251 q h0 h1
  have hs : 0 < s := RNotes.PartI.Chapter02.Entry_2_5_1.s1_pos251 q h0 h1
  have hP : 0 < P := div_pos hs ht
  have hQ : 0 < Q := div_pos hs (pow_pos ht 2)
  have hq20 : 0 < q ^ 2 := pow_pos h0 _
  have hq21 : q ^ 2 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  obtain ⟨_, _, hu, hv⟩ :=
    RNotes.PartI.Chapter02.T1RRAnalytic.k_parameterization q h0 h1
  have hU : U = RNotes.PartI.Chapter02.R q ^ 5 := by
    dsimp [U, k]
    exact hu.symm
  have hV : V = RNotes.PartI.Chapter02.R (q ^ 2) ^ 5 := by
    dsimp [V, k]
    exact hv.symm
  have hP1 :
      P = RNotes.PartI.Chapter02.T1RRAnalytic.E q /
        (q ^ ((1 : ℝ) / 6) *
          RNotes.PartI.Chapter02.T1RRAnalytic.E (q ^ 5)) := by
    simpa only [P, s, t, RNotes.PartI.Chapter02.f, neg_neg,
      RNotes.PartI.Chapter02.T1RRAnalytic.E] using
      (RNotes.PartI.Chapter02.Entry_2_5_1.part01 q h0 h1).symm
  have hQ1 :
      Q = RNotes.PartI.Chapter02.T1RRAnalytic.E (q ^ 2) /
        (q ^ ((1 : ℝ) / 3) *
          RNotes.PartI.Chapter02.T1RRAnalytic.E (q ^ 10)) := by
    simpa only [Q, s, t, RNotes.PartI.Chapter02.f, neg_neg,
      RNotes.PartI.Chapter02.T1RRAnalytic.E] using
      (RNotes.PartI.Chapter02.Entry_2_5_1.part02 q h0 h1).symm
  have hroot : (q ^ ((1 : ℝ) / 6)) ^ 6 = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    norm_num
  have hroot2 : (q ^ ((1 : ℝ) / 3)) ^ 6 = q ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    norm_num
  have hP6 : P ^ 6 = 1 / U - U - 11 := by
    rw [hP1, div_pow, mul_pow, hroot, hU]
    simpa only [RNotes.PartI.Chapter02.T1RRAnalytic.E] using
      (RNotes.PartI.Chapter02.T1RRAnalytic.rr_fifth_real q h0 h1).symm
  have hQ6 : Q ^ 6 = 1 / V - V - 11 := by
    rw [hQ1, div_pow, mul_pow, hroot2, hV]
    have he : (q ^ 2) ^ 5 = q ^ 10 := by ring
    simpa only [RNotes.PartI.Chapter02.T1RRAnalytic.E, he] using
      (RNotes.PartI.Chapter02.T1RRAnalytic.rr_fifth_real (q ^ 2) hq20 hq21).symm
  have hred :=
    RNotes.PartI.Chapter02.T1RRAlgebra.reduced
      k t s U V P Q hk hk1 ht hs hP hQ
      (by rfl) (by rfl) hP6 hQ6 (by rfl) (by rfl)
  obtain ⟨_, _, _, hS⟩ := hred
  change s ^ 2 = 1 - 4 * (k / (1 - k ^ 2)) at hS
  have hne : (1 - k ^ 2) ≠ 0 := by
    have hleft : 0 < 1 - k := by linarith
    have hright : 0 < 1 + k := by positivity
    nlinarith [mul_pos hleft hright]
  calc
    RNotes.PartI.Chapter02.Entry_2_5_1.s1 q ^ 2 =
        1 - 4 * (k / (1 - k ^ 2)) := hS
    _ = (1 - 4 * k - k ^ 2) / (1 - k ^ 2) := by
      field_simp [hne]
      ring

theorem entry_1_8_2_p01 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (hk : ((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)).re ≤ Real.sqrt 5 - 2) (hden1 : (thetaPhi ((-((q : ℂ) ^ 5)))) ≠ 0) (hden2 : (1 - (((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)) ^ 2)) ≠ 0) :
    (((thetaPhi ((-(q : ℂ)))) ^ 2) / ((thetaPhi ((-((q : ℂ) ^ 5)))) ^ 2)) = (((1 - (4 * ((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)))) - (((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)) ^ 2)) / (1 - (((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)) ^ 2))) := by
  have hq50 : 0 < q ^ 5 := pow_pos h0 _
  have hq51 : q ^ 5 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  have hphi := e182_phi q h0 h1
  have hphi5 := e182_phi (q ^ 5) hq50 hq51
  have hkEq := e182_k_bridge q h0 h1
  have hs := e182_s_ratio q h0 h1
  have hreal :
      (RNotes.PartI.Chapter02.phi (-q)) ^ 2 /
        (RNotes.PartI.Chapter02.phi (-(q ^ 5))) ^ 2 =
      (1 - 4 * RNotes.PartI.Chapter02.T1RRAnalytic.k q -
          RNotes.PartI.Chapter02.T1RRAnalytic.k q ^ 2) /
        (1 - RNotes.PartI.Chapter02.T1RRAnalytic.k q ^ 2) := by
    simpa only [RNotes.PartI.Chapter02.Entry_2_5_1.s1, div_pow] using hs
  have hcast := congrArg (fun v : ℝ => (v : ℂ)) hreal
  simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_mul] at hcast
  rw [← hphi, ← hphi5] at hcast
  rw [hkEq]
  simpa only [Complex.ofReal_pow] using hcast
end RamanujanLostNotebook.PartI


