-- Prove2me | Definitions.hex_c1.hex_88.Def_RNotes_P2M_PartI_entry_1_9_1_core_aux
-- name    : RNotes_P2M_PartI_entry_1_9_1_core_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-11T01:46:51.826755+00:00
-- url     : https://prove2.me/theorems/c188cb91-0b3b-53ce-a2ec-ef13733f8025
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_9_1_core_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_9_1_core_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 30 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_9_1_core_aux of the rnote repository at latest.

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_e0.hex_07.Def_RamanujanLostNotebook_PartI_ch01_ch1SquareRoot
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_02.hex_44.Def_RNotes_PartI_Chapter18_Entry_18_2_7
import Definitions.hex_52.hex_b2.Def_RNotes_P2M_PartI_entry_1_7_1_p03_aux
import Definitions.hex_84.hex_45.Def_RNotes_P2M_PartI_entry_1_8_2_p01
import Definitions.hex_14.hex_43.Def_RNotes_P2M_PartI_entry_1_8_1_p01
import Definitions.hex_13.hex_41.Def_RNotes_P2M_PartI_entry_1_5_1_p01
import Definitions.hex_8c.hex_39.Def_RNotes_P2M_PartI_entry_1_9_1_p02
import Definitions.hex_f9.hex_d0.Def_RNotes_P2M_PartI_entry_1_9_1_p05
import Definitions.hex_d3.hex_a5.Def_RNotes_P2M_PartI_entry_1_9_1_p08
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
Helper lemmas for `entry_1_9_1_p03/p04/p06/p07/p09`. No node header.
Notation: `u = R q`, `v = R (q^2)`, `w = R (q^4)`, `k = u*v^2`,
`A = s1 q = phi(-q)/phi(-q^5)`, `A2 = s1 (q^2)`.
-/
namespace RamanujanLostNotebook.PartI

open RNotes RNotes.PartI.Chapter02

/-! ## The theta cross identity `phi(q) phi(-q) = phi(-q^2)^2`.
Copied (with renamed helpers) from `RNotes.PartI.Chapter18.Entry_18_2_7`, where
the same lemmas are private. -/

private lemma e191c_diskSq (q : ℂ) (hq : ‖q‖ < 1) : ‖q^2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by decide)

private lemma e191c_thetaTermDiag (q : ℂ) (hq0 : q ≠ 0) (n : ℤ) :
    RNotes.ramanujanThetaTerm q q n = q^(n^2) := by
  rw [RNotes.thetaTerm_eq_jacobiTerm_of_sq q q q hq0 hq0 (by ring) n,
    div_self hq0, one_zpow, one_mul]

private lemma e191c_phiHasSum (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    HasSum (fun n : ℤ => q^(n^2)) (RNotes.PartI.Chapter18.phi q) := by
  have hd : ‖q*q‖ < 1 := by
    rw [← pow_two]
    exact e191c_diskSq q hq
  have hs : Summable (RNotes.ramanujanThetaTerm q q) :=
    RNotes.thetaSummable_of_norm_mul_lt_one q q hd
  have he : (fun n : ℤ => q^(n^2)) = RNotes.ramanujanThetaTerm q q :=
    funext (fun n => (e191c_thetaTermDiag q hq0 n).symm)
  unfold RNotes.PartI.Chapter18.phi
  rw [he]
  exact hs.hasSum

private lemma e191c_phiProduct (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    RNotes.PartI.Chapter18.phi q = RNotes.qPochhammerInfinity (-q) (q^2)^2 *
      RNotes.qPochhammerInfinity (q^2) (q^2) := by
  have he : RNotes.PartI.Chapter18.phi q = RNotes.ramanujanTheta q q := by
    unfold RNotes.PartI.Chapter18.phi RNotes.ramanujanTheta
    exact tsum_congr (fun n => (e191c_thetaTermDiag q hq0 n).symm)
  have hd : ‖q*q‖ < 1 := by
    rw [← pow_two]
    exact e191c_diskSq q hq
  rw [he, RNotes.ramanujanTheta_eq_thetaProduct q q hq0 hq0 hd,
    RNotes.ramanujanThetaProduct, show q*q=q^2 by ring]
  ring

private lemma e191c_phiCross (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    RNotes.PartI.Chapter18.phi q * RNotes.PartI.Chapter18.phi (-q) =
      RNotes.PartI.Chapter18.phi (-(q^2))^2 := by
  have hQ := e191c_diskSq q hq
  have hp : RNotes.qPochhammerInfinity (-q) (q^2) *
      RNotes.qPochhammerInfinity q (q^2) =
        RNotes.qPochhammerInfinity (q^2) ((q^2)^2) := by
    rw [mul_comm]
    exact RNotes.qPochhammerInfinity_mul_neg q (q^2) hQ
  have he : RNotes.qPochhammerInfinity (q^2) (q^2) =
      RNotes.qPochhammerInfinity (q^2) ((q^2)^2) *
        RNotes.qPochhammerInfinity ((q^2)^2) ((q^2)^2) := by
    have h := RNotes.qPochhammerInfinity_even_odd (q^2) (q^2) hQ
    rw [← pow_two (q^2)] at h
    exact h
  rw [e191c_phiProduct q hq hq0,
    e191c_phiProduct (-q) (by simpa only [norm_neg] using hq) (neg_ne_zero.mpr hq0),
    e191c_phiProduct (-(q^2)) (by simpa only [norm_neg] using hQ)
      (neg_ne_zero.mpr (pow_ne_zero 2 hq0))]
  simp only [neg_neg, neg_sq]
  calc
    _ = (RNotes.qPochhammerInfinity (-q) (q^2) *
          RNotes.qPochhammerInfinity q (q^2))^2 *
          RNotes.qPochhammerInfinity (q^2) (q^2)^2 := by ring
    _ = _ := by rw [hp, he]; ring

/-- `thetaPhi x = Chapter18.phi x` for `0 < x` in the unit disk. -/
private lemma e191c_thetaPhi_eq_phi (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    thetaPhi x = RNotes.PartI.Chapter18.phi x := by
  rw [p71_thetaPhi_eq]
  have hphi : RNotes.PartI.Chapter18.phi x = RNotes.ramanujanTheta x x := by
    unfold RNotes.PartI.Chapter18.phi RNotes.ramanujanTheta
    apply tsum_congr
    intro n
    rw [RNotes.thetaTerm_eq_jacobiTerm_of_sq x x x hx0 hx0 (by ring) n,
      div_self hx0, one_zpow, one_mul]
  exact hphi.symm

/-- L4: the cross identity for `thetaPhi`. -/
theorem e191c_cross (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    thetaPhi x * thetaPhi (-x) = thetaPhi (-(x^2))^2 := by
  have hqx : ‖x^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx (by decide)
  rw [e191c_thetaPhi_eq_phi x hx hx0,
    e191c_thetaPhi_eq_phi (-x) (by simpa only [norm_neg] using hx) (neg_ne_zero.mpr hx0),
    e191c_thetaPhi_eq_phi (-(x^2)) (by simpa only [norm_neg] using hqx)
      (neg_ne_zero.mpr (pow_ne_zero 2 hx0))]
  exact e191c_phiCross x hx hx0

/-- `thetaPhi` does not vanish in the unit disk. -/
lemma e191c_thetaPhi_ne_zero (x : ℂ) (hx : ‖x‖ < 1) : thetaPhi x ≠ 0 := by
  rw [p71_thetaPhi_eq]
  have h := RNotes.PartII.Chapter01.Entry_1_7_13.phiNeg_ne_zero (-x) (by
    change ‖-x‖ < 1
    rw [norm_neg]
    exact hx)
  rw [RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg] at h
  simpa using h

/-! ## L1: complex bridges. -/

/-- L1d: `A = s1 q` casts to `thetaPhi(-q)/thetaPhi(-q^5)`. -/
theorem e191c_A_cast (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ((RNotes.PartI.Chapter02.Entry_2_5_1.s1 q : ℝ) : ℂ) =
      thetaPhi (-(q:ℂ)) / thetaPhi (-((q:ℂ)^5)) := by
  have hq50 : 0 < q ^ 5 := pow_pos h0 _
  have hq51 : q ^ 5 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have hphi := e182_phi q h0 h1
  have hphi5 := e182_phi (q ^ 5) hq50 hq51
  have hcast : ((q ^ 5 : ℝ) : ℂ) = (q : ℂ) ^ 5 := by push_cast; ring
  rw [hphi, ← hcast, hphi5]
  simp only [RNotes.PartI.Chapter02.Entry_2_5_1.s1, RNotes.PartI.Chapter02.phi,
    Complex.ofReal_div]

/-- L1e: `A2 = s1 (q^2)` casts to `thetaPhi(-q^2)/thetaPhi(-q^10)`. -/
theorem e191c_A2_cast (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ((RNotes.PartI.Chapter02.Entry_2_5_1.s1 (q^2) : ℝ) : ℂ) =
      thetaPhi (-((q:ℂ)^2)) / thetaPhi (-((q:ℂ)^10)) := by
  have hq20 : 0 < q^2 := pow_pos h0 _
  have hq21 : q^2 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have h := e191c_A_cast (q^2) hq20 hq21
  have hcast : ((q^2 : ℝ) : ℂ) = (q:ℂ)^2 := by push_cast; ring
  have hcast2 : ((q:ℂ)^2)^5 = (q:ℂ)^10 := by ring
  rw [hcast, hcast2] at h
  exact h

/-- L1b: `ch1R (2 log q) = ↑(R (q^2))`. -/
theorem e191c_R2_bridge (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ch1R (2 * (Real.log q : ℂ)) = (RNotes.PartI.Chapter02.R (q^2) : ℂ) := by
  have hq20 : 0 < q ^ 2 := pow_pos h0 _
  have hq21 : q ^ 2 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  have hlog : (Real.log (q ^ 2) : ℂ) = 2 * (Real.log q : ℂ) := by
    rw [Real.log_pow]
    push_cast
    ring
  have hR2 := e182_R_bridge (q ^ 2) hq20 hq21
  rw [hlog] at hR2
  exact hR2

/-- L1c: `ch1R (4 log q) = ↑(R (q^4))`. -/
theorem e191c_R4_bridge (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ch1R (4 * (Real.log q : ℂ)) = (RNotes.PartI.Chapter02.R (q^4) : ℂ) := by
  have hq40 : 0 < q ^ 4 := pow_pos h0 _
  have hq41 : q ^ 4 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  have hlog : (Real.log (q ^ 4) : ℂ) = 4 * (Real.log q : ℂ) := by
    rw [Real.log_pow]
    push_cast
    ring
  have hR4 := e182_R_bridge (q ^ 4) hq40 hq41
  rw [hlog] at hR4
  exact hR4

/-! ## L2: real inputs. -/

/-- L2a (P1): `v - u^2 = u v^2 (v + u^2)`. -/
theorem e191c_P1 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    RNotes.PartI.Chapter02.R (q^2) - (RNotes.PartI.Chapter02.R q)^2 =
      RNotes.PartI.Chapter02.R q * (RNotes.PartI.Chapter02.R (q^2))^2 *
        (RNotes.PartI.Chapter02.R (q^2) + (RNotes.PartI.Chapter02.R q)^2) := by
  have hc := RNotes.PartI.Chapter03.Entry_3_2_10.entry_3_2_10_a q h0 h1
  have hu := RNotes.PartI.Chapter02.T1RRAnalytic.R_pos q h0 h1
  have hv := RNotes.PartI.Chapter02.T1RRAnalytic.R_pos (q^2) (pow_pos h0 _) (pow_lt_one₀ h0.le h1 (by norm_num))
  have hden : RNotes.PartI.Chapter02.R (q^2) + (RNotes.PartI.Chapter02.R q)^2 ≠ 0 := by
    positivity
  have hh := (div_eq_iff hden).mp hc
  simpa only [mul_assoc] using hh

/-- L2b (P2): `w - v^2 = v w^2 (w + v^2)`. -/
theorem e191c_P2 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    RNotes.PartI.Chapter02.R (q^4) - (RNotes.PartI.Chapter02.R (q^2))^2 =
      RNotes.PartI.Chapter02.R (q^2) * (RNotes.PartI.Chapter02.R (q^4))^2 *
        (RNotes.PartI.Chapter02.R (q^4) + (RNotes.PartI.Chapter02.R (q^2))^2) := by
  have hq20 : 0 < q^2 := pow_pos h0 _
  have hq21 : q^2 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have hc := RNotes.PartI.Chapter03.Entry_3_2_10.entry_3_2_10_a (q^2) hq20 hq21
  rw [show (q^2)^2 = q^4 by ring] at hc
  have hv := RNotes.PartI.Chapter02.T1RRAnalytic.R_pos (q^2) hq20 hq21
  have hw := RNotes.PartI.Chapter02.T1RRAnalytic.R_pos (q^4) (pow_pos h0 _) (pow_lt_one₀ h0.le h1 (by norm_num))
  have hden : RNotes.PartI.Chapter02.R (q^4) + (RNotes.PartI.Chapter02.R (q^2))^2 ≠ 0 := by
    positivity
  have hh := (div_eq_iff hden).mp hc
  simpa only [mul_assoc] using hh

/-- Copy of the proved node `entry_1_5_1_p01` (the helper bundle of that module omits the node theorem). -/
theorem entry_1_5_1_p01_node (t : ℂ) (ht : t.re < 0) (hden1 : ((ch1R ((4 * t))) + ((ch1R ((2 * t))) ^ 2)) ≠ 0) :
    ((ch1R (t)) * (ch1R ((4 * t)))) = (((ch1R ((4 * t))) - (((ch1R (t)) ^ 2) * (ch1R ((2 * t))))) / ((ch1R ((4 * t))) + ((ch1R ((2 * t))) ^ 2))) := by
  let r : ℂ := Complex.exp (t / 5)
  have hre : (t / (5 : ℂ)).re = t.re / 5 := by
    norm_num [Complex.div_re]
  have hr : ‖r‖ < 1 := by
    dsimp [r]
    rw [Complex.norm_exp, hre, Real.exp_lt_one_iff]
    linarith
  have h2 : Complex.exp ((2 * t) / 5) = r ^ 2 := by
    dsimp [r]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have h4 : Complex.exp ((4 * t) / 5) = r ^ 4 := by
    dsimp [r]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hu : ch1R t = entry151U r := entry151_ch1R_eq t
  have hv : ch1R (2 * t) = entry151U (r ^ 2) := by
    rw [entry151_ch1R_eq, h2]
  have hw : ch1R (4 * t) = entry151U (r ^ 4) := by
    rw [entry151_ch1R_eq, h4]
  have hf := sub_eq_zero.mp (entry151_F_zero r hr)
  rw [hu, hv, hw]
  have hden' :
      entry151U (r ^ 4) + entry151U (r ^ 2) ^ 2 ≠ 0 := by
    simpa only [hw, hv] using hden1
  apply (eq_div_iff hden').2
  exact hf

/-- L2c (P3): `u w (w + v^2) = w - u^2 v`, from Entry 1.5.1 at `t = log q`. -/
theorem e191c_P3 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    RNotes.PartI.Chapter02.R q * RNotes.PartI.Chapter02.R (q^4) *
        (RNotes.PartI.Chapter02.R (q^4) + (RNotes.PartI.Chapter02.R (q^2))^2) =
      RNotes.PartI.Chapter02.R (q^4) -
        (RNotes.PartI.Chapter02.R q)^2 * RNotes.PartI.Chapter02.R (q^2) := by
  have ht : (Real.log q : ℂ).re < 0 := by
    simpa using Real.log_neg h0 h1
  have hden1 : ch1R (4 * (Real.log q : ℂ)) + (ch1R (2 * (Real.log q : ℂ)))^2 ≠ 0 := by
    rw [e191c_R4_bridge q h0 h1, e191c_R2_bridge q h0 h1]
    exact_mod_cast (ne_of_gt (add_pos (RNotes.PartI.Chapter02.T1RRAnalytic.R_pos (q^4)
      (pow_pos h0 _) (pow_lt_one₀ h0.le h1 (by norm_num)))
      (pow_pos (RNotes.PartI.Chapter02.T1RRAnalytic.R_pos (q^2) (pow_pos h0 _)
        (pow_lt_one₀ h0.le h1 (by norm_num))) 2)))
  have h51 := entry_1_5_1_p01_node (Real.log q : ℂ) ht hden1
  rw [e182_R_bridge q h0 h1, e191c_R2_bridge q h0 h1, e191c_R4_bridge q h0 h1] at h51
  have hreal : RNotes.PartI.Chapter02.R q * RNotes.PartI.Chapter02.R (q^4) =
      (RNotes.PartI.Chapter02.R (q^4) -
        (RNotes.PartI.Chapter02.R q)^2 * RNotes.PartI.Chapter02.R (q^2)) /
        (RNotes.PartI.Chapter02.R (q^4) + (RNotes.PartI.Chapter02.R (q^2))^2) := by
    exact_mod_cast h51
  have hv := RNotes.PartI.Chapter02.T1RRAnalytic.R_pos (q^2) (pow_pos h0 _) (pow_lt_one₀ h0.le h1 (by norm_num))
  have hw := RNotes.PartI.Chapter02.T1RRAnalytic.R_pos (q^4) (pow_pos h0 _) (pow_lt_one₀ h0.le h1 (by norm_num))
  have hden : RNotes.PartI.Chapter02.R (q^4) + (RNotes.PartI.Chapter02.R (q^2))^2 ≠ 0 := by
    positivity
  field_simp [hden] at hreal
  linarith

/-- L2d (E1): `A^2 = (1 - 4k - k^2)/(1-k^2)`. -/
theorem e191c_E1 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^2 =
      (1 - 4 * RNotes.PartI.Chapter02.T1RRAnalytic.k q -
        (RNotes.PartI.Chapter02.T1RRAnalytic.k q)^2) /
      (1 - (RNotes.PartI.Chapter02.T1RRAnalytic.k q)^2) :=
  e182_s_ratio q h0 h1

/-- L2e (E1 at `q^2`): `A2^2 = (1 - 4k2 - k2^2)/(1-k2^2)` with `k2 = k (q^2)`. -/
theorem e191c_E2 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (RNotes.PartI.Chapter02.Entry_2_5_1.s1 (q^2))^2 =
      (1 - 4 * RNotes.PartI.Chapter02.T1RRAnalytic.k (q^2) -
        (RNotes.PartI.Chapter02.T1RRAnalytic.k (q^2))^2) /
      (1 - (RNotes.PartI.Chapter02.T1RRAnalytic.k (q^2))^2) :=
  e182_s_ratio (q^2) (pow_pos h0 _) (pow_lt_one₀ h0.le h1 (by norm_num))

/-- L2f: positivity of `u, v, w, k`. -/
theorem e191c_pos (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < RNotes.PartI.Chapter02.R q ∧
    0 < RNotes.PartI.Chapter02.R (q^2) ∧
    0 < RNotes.PartI.Chapter02.R (q^4) ∧
    0 < RNotes.PartI.Chapter02.T1RRAnalytic.k q := by
  refine ⟨RNotes.PartI.Chapter02.T1RRAnalytic.R_pos q h0 h1,
    RNotes.PartI.Chapter02.T1RRAnalytic.R_pos (q^2) (pow_pos h0 _) (pow_lt_one₀ h0.le h1 (by norm_num)),
    RNotes.PartI.Chapter02.T1RRAnalytic.R_pos (q^4) (pow_pos h0 _) (pow_lt_one₀ h0.le h1 (by norm_num)),
    RNotes.PartI.Chapter02.T1RRAnalytic.k_pos q h0 h1⟩

/-- L2g: `u * w < 1`. -/
theorem e191c_uw_lt_one (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    RNotes.PartI.Chapter02.R q * RNotes.PartI.Chapter02.R (q^4) < 1 := by
  obtain ⟨hu, hv, hw, _⟩ := e191c_pos q h0 h1
  have hP3 := e191c_P3 q h0 h1
  have hden : 0 < RNotes.PartI.Chapter02.R (q^4) + (RNotes.PartI.Chapter02.R (q^2))^2 := by
    positivity
  have hquot : RNotes.PartI.Chapter02.R q * RNotes.PartI.Chapter02.R (q^4) =
      (RNotes.PartI.Chapter02.R (q^4) -
        (RNotes.PartI.Chapter02.R q)^2 * RNotes.PartI.Chapter02.R (q^2)) /
        (RNotes.PartI.Chapter02.R (q^4) + (RNotes.PartI.Chapter02.R (q^2))^2) := by
    field_simp [hden.ne']
    linarith
  rw [hquot]
  rw [div_lt_one hden]
  nlinarith [sq_pos_of_pos hu, mul_pos (sq_pos_of_pos hu) hv]

/-! ## L3: Entry 1.8.1 at `+q`. -/

/-- L3: `thetaPhi(q)/thetaPhi(q^5) = (1 + u w)/(1 - u w)` (complex). -/
theorem e191c_L3 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaPhi (q:ℂ) / thetaPhi (((q:ℂ))^5) =
      (1 + (RNotes.PartI.Chapter02.R q : ℂ) * (RNotes.PartI.Chapter02.R (q^4) : ℂ)) /
      (1 - (RNotes.PartI.Chapter02.R q : ℂ) * (RNotes.PartI.Chapter02.R (q^4) : ℂ)) := by
  have ht : (Real.log q : ℂ).re < 0 := by
    simpa using Real.log_neg h0 h1
  have hden1 : thetaPhi (Complex.exp (Real.log q : ℂ) ^ 5) ≠ 0 := by
    have hbase : Complex.exp (Real.log q : ℂ) = (q:ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log h0]
    have hq5 : Complex.exp (Real.log q : ℂ) ^ 5 = (q:ℂ)^5 := by rw [hbase]
    rw [hq5]
    have hnorm : ‖(q:ℂ)^5‖ < 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
      exact pow_lt_one₀ h0.le h1 (by norm_num)
    exact e191c_thetaPhi_ne_zero _ hnorm
  have hden2 : 1 - ch1R (Real.log q : ℂ) * ch1R (4 * (Real.log q : ℂ)) ≠ 0 := by
    rw [e182_R_bridge q h0 h1, e191c_R4_bridge q h0 h1]
    have huw : RNotes.PartI.Chapter02.R q * RNotes.PartI.Chapter02.R (q^4) ≠ 1 :=
      ne_of_lt (e191c_uw_lt_one q h0 h1)
    exact sub_ne_zero.mpr (by exact_mod_cast huw.symm)
  have h := entry_1_8_1_p01 (Real.log q : ℂ) ht hden1 hden2
  have hexp : Complex.exp (Real.log q : ℂ) = (q:ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log h0]
  rw [hexp, e182_R_bridge q h0 h1, e191c_R4_bridge q h0 h1] at h
  exact h

/-! ## L5-L9: the closed forms. -/

/-- L5: `A * (1 + u w) * (1 - k2^2) = (1 - 4k2 - k2^2) * (1 - u w)`. -/
theorem e191c_L5 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    RNotes.PartI.Chapter02.Entry_2_5_1.s1 q *
        (1 + RNotes.PartI.Chapter02.R q * RNotes.PartI.Chapter02.R (q^4)) *
        (1 - (RNotes.PartI.Chapter02.T1RRAnalytic.k (q^2))^2) =
      (1 - 4 * RNotes.PartI.Chapter02.T1RRAnalytic.k (q^2) -
        (RNotes.PartI.Chapter02.T1RRAnalytic.k (q^2))^2) *
        (1 - RNotes.PartI.Chapter02.R q * RNotes.PartI.Chapter02.R (q^4)) := by
  set u : ℝ := RNotes.PartI.Chapter02.R q
  set v : ℝ := RNotes.PartI.Chapter02.R (q^2)
  set w : ℝ := RNotes.PartI.Chapter02.R (q^4)
  set k2 : ℝ := RNotes.PartI.Chapter02.T1RRAnalytic.k (q^2)
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt h0)
  have hqnorm : ‖(q:ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]; exact h1
  have hq5norm : ‖(q:ℂ)^5‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    exact pow_lt_one₀ h0.le h1 (by norm_num)
  have hq10norm : ‖(q:ℂ)^10‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    exact pow_lt_one₀ h0.le h1 (by norm_num)
  have hcross1 := e191c_cross (q:ℂ) hqnorm hqC
  have hcross2 := e191c_cross ((q:ℂ)^5) hq5norm (pow_ne_zero 5 hqC)
  -- `A * B = A2^2`, where `A = thetaPhi(-q)/thetaPhi(-q^5)`, `B = thetaPhi(q)/thetaPhi(q^5)`.
  have hAB : (thetaPhi (-(q:ℂ)) / thetaPhi (-((q:ℂ)^5))) *
      (thetaPhi (q:ℂ) / thetaPhi (((q:ℂ)^5))) =
      (thetaPhi (-((q:ℂ)^2)) / thetaPhi (-((q:ℂ)^10)))^2 := by
    have hc1 : thetaPhi (-(q:ℂ)) * thetaPhi (q:ℂ) = thetaPhi (-((q:ℂ)^2))^2 := by
      rw [mul_comm]; exact hcross1
    have hc2 : thetaPhi (((q:ℂ)^5)) * thetaPhi (-((q:ℂ)^5)) =
        thetaPhi (-((q:ℂ)^10))^2 := by
      have h := hcross2
      rw [show -(((q:ℂ)^5)^2) = -((q:ℂ)^10) by ring] at h
      exact h
    have hd1 := e191c_thetaPhi_ne_zero (-((q:ℂ)^5)) (by simpa using hq5norm)
    have hd2 := e191c_thetaPhi_ne_zero (((q:ℂ)^5)) hq5norm
    have hd3 := e191c_thetaPhi_ne_zero (-((q:ℂ)^10)) (by simpa using hq10norm)
    field_simp [hd1, hd2, hd3]
    rw [hc1, mul_comm (thetaPhi (-((q:ℂ)^5))) (thetaPhi ((q:ℂ)^5)), hc2]
    ring
  rw [← e191c_A_cast q h0 h1, e191c_L3 q h0 h1, ← e191c_A2_cast q h0 h1] at hAB
  have hE2 := e191c_E2 q h0 h1
  have hE2C : ((RNotes.PartI.Chapter02.Entry_2_5_1.s1 (q^2) : ℂ))^2 =
      ((1 - 4 * k2 - k2^2) / (1 - k2^2) : ℝ) := by
    rw [← hE2]
    push_cast
    ring
  rw [hE2C] at hAB
  have hABR : RNotes.PartI.Chapter02.Entry_2_5_1.s1 q *
        ((1 + u * w) / (1 - u * w)) = (1 - 4 * k2 - k2^2) / (1 - k2^2) := by
    exact_mod_cast hAB
  have hu : 0 < u := by dsimp only [u]; exact RNotes.PartI.Chapter02.T1RRAnalytic.R_pos q h0 h1
  have hw : 0 < w := by
    dsimp only [w]
    exact RNotes.PartI.Chapter02.T1RRAnalytic.R_pos (q^4) (pow_pos h0 _)
      (pow_lt_one₀ h0.le h1 (by norm_num))
  have hk2pos : 0 < k2 := by
    dsimp only [k2]
    exact RNotes.PartI.Chapter02.T1RRAnalytic.k_pos (q^2) (pow_pos h0 _)
      (pow_lt_one₀ h0.le h1 (by norm_num))
  have hk2lt : k2 < 1 := by
    dsimp only [k2]
    exact RNotes.PartI.Chapter02.T1RRAnalytic.k_lt_one (q^2) (pow_pos h0 _)
      (pow_lt_one₀ h0.le h1 (by norm_num))
  have huwpos : 1 + u * w ≠ 0 := by positivity
  have huwlt : u * w < 1 := by dsimp only [u, w]; exact e191c_uw_lt_one q h0 h1
  have huwneg : 1 - u * w ≠ 0 := by linarith
  have hk2ne : 1 - k2^2 ≠ 0 := by nlinarith [sq_nonneg k2]
  field_simp [huwpos, huwneg, hk2ne] at hABR
  rw [mul_comm (1 - u * w) (1 - 4 * k2 - k2^2)] at hABR
  exact hABR

/-- L6 (CRUX-LIN): `u * A = u - w * (u^2 + v)`. -/
theorem e191c_L6 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    RNotes.PartI.Chapter02.R q * RNotes.PartI.Chapter02.Entry_2_5_1.s1 q =
      RNotes.PartI.Chapter02.R q -
        RNotes.PartI.Chapter02.R (q^4) *
          ((RNotes.PartI.Chapter02.R q)^2 + RNotes.PartI.Chapter02.R (q^2)) := by
  set u : ℝ := RNotes.PartI.Chapter02.R q
  set v : ℝ := RNotes.PartI.Chapter02.R (q^2)
  set w : ℝ := RNotes.PartI.Chapter02.R (q^4)
  set k2 : ℝ := RNotes.PartI.Chapter02.T1RRAnalytic.k (q^2)
  have hL5 := e191c_L5 q h0 h1
  have hP2 := e191c_P2 q h0 h1
  have hP3 := e191c_P3 q h0 h1
  have hk2 : k2 = v * w^2 := by
    dsimp only [k2, v, w, RNotes.PartI.Chapter02.T1RRAnalytic.k]
    rw [show (q^2)^2 = q^4 by ring]
  have hu : 0 < u := by dsimp only [u]; exact RNotes.PartI.Chapter02.T1RRAnalytic.R_pos q h0 h1
  have hv : 0 < v := by
    dsimp only [v]
    exact RNotes.PartI.Chapter02.T1RRAnalytic.R_pos (q^2) (pow_pos h0 _)
      (pow_lt_one₀ h0.le h1 (by norm_num))
  have hw : 0 < w := by
    dsimp only [w]
    exact RNotes.PartI.Chapter02.T1RRAnalytic.R_pos (q^4) (pow_pos h0 _)
      (pow_lt_one₀ h0.le h1 (by norm_num))
  have hk2pos : 0 < k2 := by
    dsimp only [k2]
    exact RNotes.PartI.Chapter02.T1RRAnalytic.k_pos (q^2) (pow_pos h0 _)
      (pow_lt_one₀ h0.le h1 (by norm_num))
  have hk2lt : k2 < 1 := by
    dsimp only [k2]
    exact RNotes.PartI.Chapter02.T1RRAnalytic.k_lt_one (q^2) (pow_pos h0 _)
      (pow_lt_one₀ h0.le h1 (by norm_num))
  -- The polynomial identity behind the crux, with `k2 = v w^2` substituted.
  have hpoly : u * ((1 - 4*k2 - k2^2) * (1 - u*w)) =
      (u - w*(u^2+v)) * (1+u*w) * (1-k2^2) := by
    rw [hk2]
    linear_combination
      (u^3*w+u^2*v*w^2-u^2*w^5-u^2-u*v*w+w^3) * hP2 +
      (u*v^2*w^3-u*v*w^6+u*v*w+u*w^4-v^2*w^2-v*w^5-v+w^3) * hP3
  have hmain : u * RNotes.PartI.Chapter02.Entry_2_5_1.s1 q * (1+u*w) * (1-k2^2) =
      (u - w*(u^2+v)) * (1+u*w) * (1-k2^2) := by
    calc u * RNotes.PartI.Chapter02.Entry_2_5_1.s1 q * (1+u*w)*(1-k2^2)
        = u * (RNotes.PartI.Chapter02.Entry_2_5_1.s1 q * (1+u*w)*(1-k2^2)) := by ring
      _ = u * ((1 - 4*k2 - k2^2)*(1-u*w)) := by rw [hL5]
      _ = (u - w*(u^2+v))*(1+u*w)*(1-k2^2) := hpoly
  have huw : 1 + u * w ≠ 0 := by positivity
  have hk2ne : 1 - k2^2 ≠ 0 := by nlinarith [sq_nonneg k2]
  have hdiv : u * RNotes.PartI.Chapter02.Entry_2_5_1.s1 q = u - w*(u^2+v) := by
    have h := hmain
    field_simp [huw, hk2ne] at h
    exact h
  exact hdiv

/-- L7: `U = -2u/(1-k)`, where `U = (A-1)/w`. -/
theorem e191c_L7 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ((RNotes.PartI.Chapter02.Entry_2_5_1.s1 q - 1) /
        RNotes.PartI.Chapter02.R (q^4)) =
      -2 * RNotes.PartI.Chapter02.R q /
        (1 - RNotes.PartI.Chapter02.T1RRAnalytic.k q) := by
  set u : ℝ := RNotes.PartI.Chapter02.R q with hu
  set v : ℝ := RNotes.PartI.Chapter02.R (q^2) with hv
  set w : ℝ := RNotes.PartI.Chapter02.R (q^4) with hw
  set k : ℝ := RNotes.PartI.Chapter02.T1RRAnalytic.k q with hk
  have hupos : 0 < u := by rw [hu]; exact RNotes.PartI.Chapter02.T1RRAnalytic.R_pos q h0 h1
  have hkv : k = u * v^2 := by
    rw [hk, hu, hv]; exact rfl
  have hklt : k < 1 := by rw [hk]; exact RNotes.PartI.Chapter02.T1RRAnalytic.k_lt_one q h0 h1
  have hL6 := e191c_L6 q h0 h1
  have hP1 := e191c_P1 q h0 h1
  have hUreal : (RNotes.PartI.Chapter02.Entry_2_5_1.s1 q - 1) / w = -(u^2 + v) / u := by
    have hu0 : RNotes.PartI.Chapter02.R q ≠ 0 :=
      ne_of_gt (RNotes.PartI.Chapter02.T1RRAnalytic.R_pos q h0 h1)
    have hw0 : RNotes.PartI.Chapter02.R (q^4) ≠ 0 :=
      ne_of_gt (RNotes.PartI.Chapter02.T1RRAnalytic.R_pos (q^4) (pow_pos h0 _)
        (pow_lt_one₀ h0.le h1 (by norm_num)))
    rw [hu, hv, hw]
    field_simp [hu0, hw0]
    linarith [hL6]
  have hkey : (1 - k) * (v + u^2) = 2 * u^2 := by
    have h := hP1
    rw [← hu, ← hv, ← hkv] at h
    nlinarith
  have h1k : 1 - k ≠ 0 := by linarith
  have hfin : -(u^2 + v) / u = -2 * u / (1 - k) := by
    field_simp [hupos.ne', h1k]
    nlinarith [hkey]
  rw [hUreal]
  exact hfin

/-- The complex LHS of p02 is `↑((A-1)/w)`. -/
theorem e191c_U_cast (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (((RNotes.PartI.Chapter02.Entry_2_5_1.s1 q - 1) /
        RNotes.PartI.Chapter02.R (q^4) : ℝ) : ℂ) =
      (-2 * Complex.exp (((Real.log q : ℂ) / 5)) *
        ramanujanTheta (-((q:ℂ)^3)) (-((q:ℂ)^7))) / thetaPhi (-((q:ℂ)^5)) := by
  have hp02 := entry_1_9_1_p02 q h0 h1
  rw [← e191c_A_cast q h0 h1, e191c_R4_bridge q h0 h1] at hp02
  push_cast
  rw [← hp02]

/-- The complex LHS of p05 is `↑((1+A)*w)`. -/
theorem e191c_V_cast (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (((1 + RNotes.PartI.Chapter02.Entry_2_5_1.s1 q) *
        RNotes.PartI.Chapter02.R (q^4) : ℝ) : ℂ) =
      2 * (Complex.exp (((Real.log q : ℂ) / 5)))^4 *
        ramanujanTheta (-(q:ℂ)) (-((q:ℂ)^9)) / thetaPhi (-((q:ℂ)^5)) := by
  have hp05 := entry_1_9_1_p05 q h0 h1
  rw [← e191c_A_cast q h0 h1, e191c_R4_bridge q h0 h1] at hp05
  push_cast
  rw [add_comm (1:ℂ) (↑(RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)), ← hp05]

/-- L8: `V = 2k/((1+k)u)`. -/
theorem e191c_L8 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ((1 + RNotes.PartI.Chapter02.Entry_2_5_1.s1 q) *
        RNotes.PartI.Chapter02.R (q^4)) =
      2 * RNotes.PartI.Chapter02.T1RRAnalytic.k q /
        ((1 + RNotes.PartI.Chapter02.T1RRAnalytic.k q) * RNotes.PartI.Chapter02.R q) := by
  set u : ℝ := RNotes.PartI.Chapter02.R q with hu
  set v : ℝ := RNotes.PartI.Chapter02.R (q^2) with hv
  set w : ℝ := RNotes.PartI.Chapter02.R (q^4) with hw
  set k : ℝ := RNotes.PartI.Chapter02.T1RRAnalytic.k q with hk
  have hupos : 0 < u := by rw [hu]; exact RNotes.PartI.Chapter02.T1RRAnalytic.R_pos q h0 h1
  have hkpos : 0 < k := by rw [hk]; exact RNotes.PartI.Chapter02.T1RRAnalytic.k_pos q h0 h1
  have hklt : k < 1 := by rw [hk]; exact RNotes.PartI.Chapter02.T1RRAnalytic.k_lt_one q h0 h1
  have hkne : 1 - k^2 ≠ 0 := by nlinarith [sq_nonneg k]
  have h1k : 1 - k ≠ 0 := by linarith
  have h1kplus : 1 + k ≠ 0 := by positivity
  have hUcast := e191c_U_cast q h0 h1
  have hVcast := e191c_V_cast q h0 h1
  -- p08: `U * V = A^2 - 1`.
  have hp08 := entry_1_9_1_p08 q h0 h1
  rw [← e191c_A_cast q h0 h1] at hp08
  have hVU : ((1 + RNotes.PartI.Chapter02.Entry_2_5_1.s1 q) * w) *
      ((RNotes.PartI.Chapter02.Entry_2_5_1.s1 q - 1) / w) =
        (RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^2 - 1 := by
    have h := hp08
    rw [← hVcast, ← hUcast] at h
    have h' : ((1 + RNotes.PartI.Chapter02.Entry_2_5_1.s1 q) *
        RNotes.PartI.Chapter02.R (q^4)) *
        ((RNotes.PartI.Chapter02.Entry_2_5_1.s1 q - 1) /
          RNotes.PartI.Chapter02.R (q^4)) =
        (RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^2 - 1 := by
      rw [mul_comm] at h
      exact_mod_cast h
    rw [hw]
    exact h'
  -- L7 gives `U` explicitly.
  have hL7' : (RNotes.PartI.Chapter02.Entry_2_5_1.s1 q - 1) / w = -2*u/(1-k) := by
    rw [hw, hu, hk]
    exact e191c_L7 q h0 h1
  have hU : (RNotes.PartI.Chapter02.Entry_2_5_1.s1 q - 1) / w ≠ 0 := by
    rw [hL7']
    exact div_ne_zero (mul_ne_zero (by norm_num) hupos.ne') h1k
  have hV : (1 + RNotes.PartI.Chapter02.Entry_2_5_1.s1 q) * w =
      ((RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^2 - 1) /
        ((RNotes.PartI.Chapter02.Entry_2_5_1.s1 q - 1) / w) := by
    rw [eq_div_iff hU]
    exact hVU
  have hA2m1 : (RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^2 - 1 = -4*k/(1-k^2) := by
    have h := e191c_E1 q h0 h1
    rw [← hk] at h
    field_simp [hkne] at h ⊢
    linarith
  rw [hV, hA2m1, hL7']
  field_simp [hkne, h1k, h1kplus, hupos.ne']
  ring

/-- `ch1SquareRoot` agrees with `Real.sqrt` on nonnegative reals. -/
theorem e191c_sqrt (r : ℝ) (hr : 0 ≤ r) :
    ch1SquareRoot (r : ℂ) = ((Real.sqrt r : ℝ) : ℂ) := by
  unfold ch1SquareRoot
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hr]
  congr 1
  push_cast
  ring

/-- L9: `Real.sqrt (A^4 - 2 A^2 + 5) = 2(1+k^2)/(1-k^2)`. -/
theorem e191c_L9 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    Real.sqrt ((RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^4 -
        2 * (RNotes.PartI.Chapter02.Entry_2_5_1.s1 q)^2 + 5) =
      2 * (1 + (RNotes.PartI.Chapter02.T1RRAnalytic.k q)^2) /
        (1 - (RNotes.PartI.Chapter02.T1RRAnalytic.k q)^2) := by
  set A : ℝ := RNotes.PartI.Chapter02.Entry_2_5_1.s1 q with hA
  set k : ℝ := RNotes.PartI.Chapter02.T1RRAnalytic.k q with hk
  have hkpos : 0 < k := by rw [hk]; exact RNotes.PartI.Chapter02.T1RRAnalytic.k_pos q h0 h1
  have hklt : k < 1 := by rw [hk]; exact RNotes.PartI.Chapter02.T1RRAnalytic.k_lt_one q h0 h1
  have hkne : 1 - k^2 ≠ 0 := by nlinarith [sq_nonneg k]
  have hE1 := e191c_E1 q h0 h1
  rw [← hk] at hE1
  have hsq : A^4 - 2*A^2 + 5 = (2*(1+k^2)/(1-k^2))^2 := by
    have h2 : A^4 = (A^2)^2 := by ring
    rw [h2, hE1]
    field_simp [hkne]
    ring
  have hnonneg : 0 ≤ 2*(1+k^2)/(1-k^2) := by
    have hden : 0 < 1 - k^2 := by nlinarith [sq_nonneg k]
    positivity
  rw [hsq]
  exact Real.sqrt_sq hnonneg

/-- `ch1SquareRoot` of the polynomial `A^4 - 2A^2 + 5` (with real `A`) is the cast of
the real square root. -/
theorem e191c_sqrt_poly (A : ℝ) (hA : 0 ≤ A^4 - 2*A^2 + 5) :
    ch1SquareRoot (((A : ℂ))^4 - 2 * (A : ℂ)^2 + 5) =
      ((Real.sqrt (A^4 - 2*A^2 + 5) : ℝ) : ℂ) := by
  have hcast : (((A : ℂ))^4 - 2 * (A : ℂ)^2 + 5 : ℂ) =
      (((A^4 - 2*A^2 + 5 : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [hcast, e191c_sqrt _ hA]

end RamanujanLostNotebook.PartI


