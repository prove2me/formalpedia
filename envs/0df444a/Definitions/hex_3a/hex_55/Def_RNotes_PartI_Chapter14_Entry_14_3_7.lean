-- Prove2me | Definitions.hex_3a.hex_55.Def_RNotes_PartI_Chapter14_Entry_14_3_7
-- name    : RNotes_PartI_Chapter14_Entry_14_3_7
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:04:15.857051+00:00
-- url     : https://prove2.me/theorems/3a5549e7-03f2-5d1e-a349-079c95de5a0b
-- title:
--   Lost Notebook formalization support module PartI.Chapter14.Entry_14_3_7
-- statement:
--   Support module `RNotes.PartI.Chapter14.Entry_14_3_7` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 57 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter14.Entry_14_3_7 of the rnote repository at 10f18208.

import Definitions.hex_cb.hex_58.Def_RNotes_PartI_Chapter14_Statements
import Definitions.hex_04.hex_ec.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAddition
import Definitions.hex_3c.hex_24.Def_RNotes_PartII_Chapter01_QPochhammerLogDerivative
import Definitions.hex_da.hex_71.Def_RNotes_PartII_Chapter03_Entry_3_3_4
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 14.3.7

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 14.3.7.
The statement is the proposition `RNotes.PartI.Chapter14.entry_14_3_7` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter14.Entry_14_3_7

open RNotes RNotes.PartI.Chapter14

open Filter Set MeasureTheory intervalIntegral
open scoped Topology BigOperators
open RNotes.PartIII.Chapter02.Entry_2_1_2.GDup
open RNotes.PartIII.Basic.QSeries
open RNotes.PartII.Chapter01.QPochhammerLogDerivative

noncomputable section

local notation "P" => thetaPair212
local notation "T" => thetaLog212

private theorem pow_disk (x : ℂ) (hx : ‖x‖ < 1) (m : ℕ) (hm : m ≠ 0) :
    ‖x ^ m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg x) hx hm

private theorem denom_lower (Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) :
    1 - ‖Q‖ ≤ ‖1 - Q ^ (n + 1)‖ := by
  have h : ‖Q ^ (n + 1)‖ ≤ ‖Q‖ := by
    rw [norm_pow]
    simpa using (pow_le_pow_of_le_one (norm_nonneg Q) hQ.le
      (show 1 ≤ n + 1 by omega))
  have h' := norm_sub_norm_le (1 : ℂ) (Q ^ (n + 1))
  rw [norm_one] at h'
  linarith

private theorem denom_ne (Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) :
    1 - Q ^ (n + 1) ≠ 0 :=
  norm_pos_iff.mp ((sub_pos.mpr hQ).trans_le (denom_lower Q hQ n))

private def lterm (Q x : ℂ) (n : ℕ) : ℂ :=
  x ^ (n + 1) / (1 - Q ^ (n + 1))

private def L (Q x : ℂ) : ℂ := ∑' n : ℕ, lterm Q x n

private theorem L_summable (Q x : ℂ) (hQ : ‖Q‖ < 1) (hx : ‖x‖ < 1) :
    Summable (lterm Q x) := by
  have h : Summable (fun n : ℕ => ‖x‖ ^ (n + 1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (norm_nonneg x) hx)
  apply Summable.of_norm_bounded (g := fun n => ‖x‖ ^ (n + 1) / (1 - ‖Q‖))
    (h.div_const _)
  intro n
  rw [lterm, norm_div, norm_pow]
  exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hQ) (denom_lower Q hQ n)

private theorem geom_shift (w : ℂ) (hw : ‖w‖ < 1) :
    (∑' n : ℕ, w ^ (n + 1)) = w / (1 - w) := by
  simp_rw [pow_succ']
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hw, div_eq_mul_inv]

-- Separate the majorant from the Fubini calculation.
private theorem L_grid_summable (Q x : ℂ) (hQ : ‖Q‖ < 1) (hx : ‖x‖ < 1) :
    Summable (fun p : ℕ × ℕ => (x * Q ^ p.1) ^ (p.2 + 1)) := by
  have hgeom1 : Summable (fun n : ℕ => ‖Q‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg Q) hQ
  have hgeom2 : Summable (fun n : ℕ => ‖x‖ ^ (n + 1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (norm_nonneg x) hx)
  have hmajor : Summable (fun p : ℕ × ℕ => ‖Q‖ ^ p.1 * ‖x‖ ^ (p.2+1)) :=
    hgeom1.mul_of_nonneg hgeom2 (fun _ => by positivity) (fun _ => by positivity)
  apply hmajor.of_norm_bounded
  intro p
  change ‖(x * Q ^ p.1) ^ (p.2 + 1)‖ ≤ ‖Q‖ ^ p.1 * ‖x‖ ^ (p.2+1)
  have he : p.1 ≤ p.1 * (p.2+1) := by
    simpa only [Nat.mul_one] using
      (Nat.mul_le_mul_left p.1 (show 1 ≤ p.2+1 by omega))
  have hb : ‖Q‖ ^ (p.1 * (p.2+1)) ≤ ‖Q‖ ^ p.1 :=
    pow_le_pow_of_le_one (norm_nonneg Q) hQ.le he
  simp only [norm_pow, norm_mul, mul_pow, ← pow_mul]
  calc
    _ ≤ ‖x‖ ^ (p.2+1) * ‖Q‖ ^ p.1 :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := mul_comm _ _

set_option maxHeartbeats 1600000 in
private theorem L_rows (Q x : ℂ) (hQ : ‖Q‖ < 1) (hx : ‖x‖ < 1) :
    x * (∑' n : ℕ, lambertTerm x Q n) = L Q x := by
  let f : ℕ × ℕ → ℂ := fun p => (x * Q ^ p.1) ^ (p.2 + 1)
  have hf : Summable f := L_grid_summable Q x hQ hx
  have hrow (n : ℕ) : (∑' m : ℕ, f (n,m)) = x * lambertTerm x Q n := by
    have hn : ‖x * Q ^ n‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc
        _ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left
          (pow_le_one₀ (norm_nonneg Q) hQ.le) (norm_nonneg x)
        _ < 1 := by simpa
    change (∑' m : ℕ, (x * Q ^ n) ^ (m + 1)) = _
    rw [geom_shift _ hn, lambertTerm, mul_div_assoc]
  have hcol (m : ℕ) : (∑' n : ℕ, f (n,m)) = lterm Q x m := by
    have he : (fun n : ℕ => f (n,m)) =
        fun n => x ^ (m + 1) * (Q ^ (m + 1)) ^ n := by
      funext n
      simp only [f, mul_pow, ← pow_mul]
      rw [Nat.mul_comm n (m + 1)]
    have hm : ‖Q ^ (m+1)‖ < 1 := pow_disk Q hQ (m+1) (by omega)
    rw [he, tsum_mul_left, tsum_geometric_of_norm_lt_one hm, lterm, div_eq_mul_inv]
  have hswap : Summable (fun p : ℕ × ℕ => f (p.2,p.1)) :=
    hf.comp_injective (Equiv.prodComm ℕ ℕ).injective
  unfold L
  rw [← tsum_mul_left]
  calc
    _ = ∑' n : ℕ, ∑' m : ℕ, f (n,m) := tsum_congr (fun n => (hrow n).symm)
    _ = ∑' p : ℕ × ℕ, f p := hf.tsum_prod.symm
    _ = ∑' p : ℕ × ℕ, f (p.2,p.1) := ((Equiv.prodComm ℕ ℕ).tsum_eq f).symm
    _ = ∑' m : ℕ, ∑' n : ℕ, f (n,m) := hswap.tsum_prod
    _ = _ := tsum_congr hcol

private theorem P_disk_ne (Q x : ℂ) (hQ : ‖Q‖ < 1)
    (hx : ‖x‖ < 1) : qPochhammerInfinity x Q ≠ 0 :=
  qPochhammerInfinity_ne_zero_of_finiteQPoch x Q hQ
    (finiteQPoch_ne_zero_of_norm_lt_one x Q hx hQ)

private theorem T_expansion (Q x : ℂ) (hQ : ‖Q‖ < 1) (hx0 : x ≠ 0)
    (hx : ‖x‖ < 1) (hy : ‖Q / x‖ < 1) :
    T Q x = L Q x - L Q (Q / x) := by
  have h1 := hasDerivAt_qPochhammerInfinity (z := x) (Q := Q) hx hQ
  have h2 := hasDerivAt_qPochhammerInfinity (z := Q / x) (Q := Q) hy hQ
  have hi : HasDerivAt (fun z : ℂ => Q / z) (Q * -(x ^ 2)⁻¹) x := by
    simpa only [div_eq_mul_inv] using (hasDerivAt_inv hx0).const_mul Q
  have hd := h1.mul (h2.comp x hi)
  have hd' : HasDerivAt (P Q) _ x := hd
  unfold thetaLog212
  rw [logDeriv_apply, hd'.deriv, ← L_rows Q x hQ hx, ← L_rows Q (Q / x) hQ hy]
  unfold thetaPair212
  change _ = _
  have hn1 := P_disk_ne Q x hQ hx
  have hn2 := P_disk_ne Q (Q / x) hQ hy
  change -x * (_ / (qPochhammerInfinity x Q * qPochhammerInfinity (Q / x) Q)) = _
  simp only [Function.comp_apply]
  field_simp [hx0, hn1, hn2] <;> ring

private theorem annulus_ratio (Q x : ℂ) (hl : ‖Q‖ < ‖x‖) :
    ‖Q / x‖ < 1 := by
  rw [norm_div]
  exact (div_lt_one ((norm_nonneg Q).trans_lt hl)).2 hl

private theorem orbit_between (Q x : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hl : ‖Q‖ < ‖x‖) (hu : ‖x‖ < ‖Q‖⁻¹) (hx : x ≠ 1) :
    ∀ k : ℤ, x ≠ Q ^ k := by
  intro k he
  have hρ := norm_pos_iff.mpr hQ0
  have hn : ‖x‖ = ‖Q‖ ^ k := by rw [he, norm_zpow]
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast] at hn he
    cases n with
    | zero => exact hx (by simpa using he)
    | succ n =>
      have hb : ‖Q‖ ^ (n + 1) ≤ ‖Q‖ := by
        simpa using (pow_le_pow_of_le_one (norm_nonneg Q) hQ.le
          (show 1 ≤ n + 1 by omega))
      exact (not_le_of_gt hl) (hn.trans_le hb)
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast] at hn
    have hb : ‖Q‖ ^ (n + 1) ≤ ‖Q‖ := by
      simpa using (pow_le_pow_of_le_one (norm_nonneg Q) hQ.le
        (show 1 ≤ n + 1 by omega))
    have hi : ‖Q‖⁻¹ ≤ (‖Q‖ ^ (n + 1))⁻¹ := by
      exact (inv_le_inv₀ hρ (pow_pos hρ _)).2 hb
    exact (not_le_of_gt hu) (by rw [hn]; exact hi)

private theorem inv_gt_one (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) :
    1 < ‖Q‖⁻¹ := by
  rw [← one_div]
  exact (lt_div_iff₀ (norm_pos_iff.mpr hQ0)).2 (by simpa)

private theorem orbit_annulus (Q x : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hl : ‖Q‖ < ‖x‖) (hu : ‖x‖ < 1) : ∀ k : ℤ, x ≠ Q ^ k :=
  orbit_between Q x hQ hQ0 hl (hu.trans (inv_gt_one Q hQ hQ0))
    (fun h => by subst x; simpa using hu)

private def geom (s : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), s ^ j

private def geomInv (s : ℂ) (n : ℕ) : ℂ := s⁻¹ * geom s⁻¹ n

private theorem geom_eq (s : ℂ) (n : ℕ) :
    (s - 1) * geom s n = s ^ (n + 1) - 1 := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    unfold geom at ih ⊢
    rw [show Nat.succ n + 1 = (n + 1) + 1 by omega, Finset.sum_range_succ,
      mul_add, ih, pow_succ]
    ring

private theorem geomInv_eq (s : ℂ) (hs : s ≠ 0) (n : ℕ) :
    (s - 1) * geomInv s n = 1 - (s⁻¹) ^ (n + 1) := by
  have h := geom_eq s⁻¹ n
  unfold geomInv
  have he : (s - 1) * s⁻¹ = -(s⁻¹ - 1) := by field_simp [hs] <;> ring
  rw [← mul_assoc, he, neg_mul, h]
  ring

private theorem geom_bound (s : ℂ) (R : ℝ) (hR : 1 ≤ R) (hs : ‖s‖ ≤ R)
    (n : ℕ) : ‖geom s n‖ ≤ (n + 1 : ℝ) * R ^ n := by
  unfold geom
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), ‖s ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (n + 1), R ^ n := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.mem_range] at hj
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg s) hs _).trans
        (pow_le_pow_right₀ hR (by omega))
    _ = _ := by simp

private def dterm (Q t s : ℂ) (n : ℕ) : ℂ :=
  (t ^ (n + 1) * (geom s n) ^ 2 -
    (t ^ 2) ^ (n + 1) * (geomInv s n) ^ 2) / (1 - Q ^ (n + 1))

private def DD (Q t s : ℂ) : ℂ := ∑' n : ℕ, dterm Q t s n

private theorem dterm_cont (Q t : ℂ) (n : ℕ) :
    ContinuousAt (fun s => dterm Q t s n) (1 : ℂ) := by
  have hi : ContinuousAt (fun s : ℂ => s⁻¹) 1 := continuousAt_inv₀ one_ne_zero
  unfold dterm geomInv geom
  fun_prop

private theorem dterm_bound (Q t s : ℂ) (hQ : ‖Q‖ < 1) (ht : ‖t‖ < 1)
    (R : ℝ) (hR : 1 ≤ R) (hs : ‖s‖ ≤ R) (hsi : ‖s⁻¹‖ ≤ R) (n : ℕ) :
    ‖dterm Q t s n‖ ≤ (2 / (1 - ‖Q‖)) * (n + 1 : ℝ) ^ 2 *
      (‖t‖ * R ^ 2) ^ (n + 1) := by
  have hR0 : 0 ≤ R := by linarith
  have hgeom : ‖geom s n‖ ≤ (n + 1 : ℝ) * R ^ (n + 1) := by
    apply (geom_bound s R hR hs n).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_right₀ hR (by omega)
  have hgeomi : ‖geomInv s n‖ ≤ (n + 1 : ℝ) * R ^ (n + 1) := by
    rw [geomInv, norm_mul]
    calc
      _ ≤ R * ((n + 1 : ℝ) * R ^ n) :=
        mul_le_mul hsi (geom_bound s⁻¹ R hR hsi n) (norm_nonneg _) hR0
      _ = _ := by rw [pow_succ]; ring
  have htp : ‖t ^ 2‖ ≤ ‖t‖ := by
    rw [norm_pow, pow_two]
    exact mul_le_of_le_one_right (norm_nonneg t) ht.le
  let B : ℝ := (n + 1 : ℝ) * R ^ (n + 1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have h1 : ‖t ^ (n + 1) * (geom s n) ^ 2‖ ≤ ‖t‖ ^ (n + 1) * B ^ 2 := by
    rw [norm_mul, norm_pow, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgeom 2) (by positivity)
  have h2 : ‖(t ^ 2) ^ (n + 1) * (geomInv s n) ^ 2‖ ≤ ‖t‖ ^ (n + 1) * B ^ 2 := by
    rw [norm_mul, norm_pow (t ^ 2) (n+1), norm_pow (geomInv s n) 2]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg (t^2)) htp (n+1))
      (pow_le_pow_left₀ (norm_nonneg (geomInv s n)) hgeomi 2) (by positivity) (by positivity)
  rw [dterm, norm_div]
  calc
    _ ≤ (‖t‖ ^ (n + 1) * B ^ 2 + ‖t‖ ^ (n + 1) * B ^ 2) /
        (1 - ‖Q‖) := by
      refine (div_le_div_of_nonneg_left (norm_nonneg _)
        (sub_pos.mpr hQ) (denom_lower Q hQ n)).trans ?_
      exact div_le_div_of_nonneg_right
        ((norm_sub_le _ _).trans (add_le_add h1 h2)) (sub_pos.mpr hQ).le
    _ = _ := by
      dsimp [B]
      have he : (R ^ (n + 1)) ^ 2 = (R ^ 2) ^ (n + 1) := by
        rw [← pow_mul, Nat.mul_comm (n + 1) 2, pow_mul]
      rw [mul_pow, mul_pow, he]
      ring

private theorem DD_tendsto (Q t : ℂ) (hQ : ‖Q‖ < 1) (ht : ‖t‖ < 1) (ht0 : t ≠ 0) :
    Tendsto (DD Q t) (𝓝[≠] (1 : ℂ)) (𝓝 (DD Q t 1)) := by
  have htpos := norm_pos_iff.mpr ht0
  let R : ℝ := Real.sqrt ((1 + ‖t‖) / (2 * ‖t‖))
  have hR2 : R ^ 2 = (1 + ‖t‖) / (2 * ‖t‖) :=
    Real.sq_sqrt (by positivity)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR : 1 < R := by
    have he : 1 < (1 + ‖t‖) / (2 * ‖t‖) :=
      (lt_div_iff₀ (by positivity)).2 (by linarith)
    rw [← hR2] at he
    nlinarith
  let r : ℝ := ‖t‖ * R ^ 2
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr : r < 1 := by
    dsimp [r]
    rw [hR2]
    have he : ‖t‖ * ((1 + ‖t‖) / (2 * ‖t‖)) = (1 + ‖t‖) / 2 := by
      field_simp [ne_of_gt htpos] <;> ring
    rw [he]
    linarith
  have hs0 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])
  have hs : Summable (fun n : ℕ => (2 / (1 - ‖Q‖)) * ((n + 1 : ℝ) ^ 2 * r ^ (n + 1))) := by
    exact (show Summable (fun n : ℕ => (n+1 : ℝ)^2 * r^(n+1)) from by
      simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hs0).mul_left _
  have hs' : Summable (fun n : ℕ => (2 / (1 - ‖Q‖)) * (n + 1 : ℝ) ^ 2 * r ^ (n + 1)) := by
    simpa only [mul_assoc] using hs
  have hn : ∀ᶠ s : ℂ in 𝓝[≠] (1 : ℂ), ‖s‖ < R :=
    nhdsWithin_le_nhds ((continuousAt_id.norm.tendsto.eventually
      (isOpen_Iio.mem_nhds (by simpa using hR))) :
        ∀ᶠ s : ℂ in 𝓝 1, ‖s‖ < R)
  have hni : ∀ᶠ s : ℂ in 𝓝[≠] (1 : ℂ), ‖s⁻¹‖ < R :=
    nhdsWithin_le_nhds (((continuousAt_inv₀ (one_ne_zero : (1:ℂ) ≠ 0)).norm.tendsto.eventually
      (isOpen_Iio.mem_nhds (by simpa using hR))) :
        ∀ᶠ s : ℂ in 𝓝 1, ‖s⁻¹‖ < R)
  unfold DD
  apply tendsto_tsum_of_dominated_convergence hs'
  · intro n
    exact (dterm_cont Q t n).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [hn, hni] with s h1 h2
    exact dterm_bound Q t s hQ ht R hR.le h1.le h2.le

private def lpair (Q z : ℂ) (n : ℕ) : ℂ := lterm Q z n - lterm Q (Q / z) n

private theorem lpair_summable (Q z : ℂ) (hQ : ‖Q‖ < 1)
    (hl : ‖Q‖ < ‖z‖) (hu : ‖z‖ < 1) : Summable (lpair Q z) :=
  (L_summable Q z hQ hu).sub (L_summable Q (Q / z) hQ (annulus_ratio Q z hl))

private theorem T_lpair (Q z : ℂ) (hQ : ‖Q‖ < 1)
    (hl : ‖Q‖ < ‖z‖) (hu : ‖z‖ < 1) :
    T Q z = ∑' n : ℕ, lpair Q z n := by
  have hz := norm_pos_iff.mp ((norm_nonneg Q).trans_lt hl)
  have hy := annulus_ratio Q z hl
  rw [T_expansion Q z hQ hz hu hy]
  unfold L lpair
  exact ((L_summable Q z hQ hu).tsum_sub (L_summable Q (Q / z) hQ hy)).symm

private theorem finite_difference (Q t s : ℂ) (hQ : ‖Q‖ < 1)
    (ht0 : t ≠ 0) (hs0 : s ≠ 0) (hQt : Q / t = t ^ 2)
    (hl : ‖Q‖ < ‖t‖) (hu : ‖t‖ < 1)
    (hl1 : ‖Q‖ < ‖t*s‖) (hu1 : ‖t*s‖ < 1)
    (hl2 : ‖Q‖ < ‖t*s^2‖) (hu2 : ‖t*s^2‖ < 1) :
    2*T Q (t*s) - T Q t - T Q (t*s^2) = -(s-1)^2 * DD Q t s := by
  have h1 := lpair_summable Q (t*s) hQ hl1 hu1
  have h0 := lpair_summable Q t hQ hl hu
  have h2 := lpair_summable Q (t*s^2) hQ hl2 hu2
  rw [T_lpair Q (t*s) hQ hl1 hu1, T_lpair Q t hQ hl hu,
    T_lpair Q (t*s^2) hQ hl2 hu2, ← tsum_mul_left,
    ← (h1.mul_left 2).tsum_sub h0,
    ← ((h1.mul_left 2).sub h0).tsum_sub h2]
  unfold DD
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  have hp1 : Q / (t*s) = t^2*s⁻¹ := by
    rw [← hQt]
    field_simp [ht0, hs0] <;> ring
  have hp2 : Q / (t*s^2) = t^2*(s⁻¹)^2 := by
    rw [← hQt]
    field_simp [ht0, hs0] <;> ring
  have he (w : ℂ) : (w^2)^(n+1) = (w^(n+1))^2 := by
    rw [← pow_mul, Nat.mul_comm 2 (n+1), pow_mul]
  have hg : s^(n+1) = 1+(s-1)*geom s n := by
    linear_combination -(geom_eq s n)
  have hi : (s⁻¹)^(n+1) = 1-(s-1)*geomInv s n := by
    linear_combination (geomInv_eq s hs0 n)
  simp only [lpair, lterm, dterm, hp1, hp2, mul_pow, he s, he s⁻¹, hQt, hg, hi]
  ring

private theorem near_norm {f : ℂ → ℂ} (hf : ContinuousAt f 1) {l u : ℝ}
    (hl : l < ‖f 1‖) (hu : ‖f 1‖ < u) :
    ∀ᶠ s in 𝓝[≠] (1 : ℂ), l < ‖f s‖ ∧ ‖f s‖ < u := by
  apply nhdsWithin_le_nhds
  exact (hf.norm.tendsto.eventually (isOpen_Ioo.mem_nhds ⟨hl, hu⟩))

private def productLimit (Q t s : ℂ) : ℂ :=
  qPochhammerInf Q Q ^ 2 * P Q ((t*s)*(t*s)) * pochSym212 Q s ^ 2 /
    (P Q (t*s) * P Q (t*s) * P Q t⁻¹ * P Q (t*s^2))

-- Explicitly type both sides of the composition to avoid higher-order
-- unification unfolding the infinite products.
private theorem pair_comp_cont (Q : ℂ) (hQ : ‖Q‖ < 1) (g : ℂ → ℂ)
    (hg : ContinuousAt g 1) (hg0 : g 1 ≠ 0) :
    ContinuousAt (fun s : ℂ => P Q (g s)) 1 := by
  have hp : ContinuousAt (P Q) (g 1) :=
    (thetaPair_differentiableAt212 Q (g 1) hQ hg0).continuousAt
  exact hp.comp hg

private theorem poch_comp_cont (Q : ℂ) (hQ : ‖Q‖ < 1) (g : ℂ → ℂ)
    (hg : ContinuousAt g 1) :
    ContinuousAt (fun s : ℂ => qPochhammerInf (g s) Q) 1 := by
  have hp : ContinuousAt (fun z : ℂ => qPochhammerInf z Q) (g 1) :=
    (poch_differentiable212 Q hQ (g 1)).continuousAt
  exact hp.comp hg

set_option maxHeartbeats 1600000 in
private theorem productLimit_cont (Q t : ℂ) (hQ : ‖Q‖ < 1) (ht0 : t ≠ 0)
    (hP : P Q t ≠ 0) (hPi : P Q t⁻¹ ≠ 0) :
    ContinuousAt (productLimit Q t) 1 := by
  have h1 : ContinuousAt (fun s : ℂ => P Q (t*s)) 1 :=
    pair_comp_cont Q hQ (fun s => t*s) (by fun_prop) (by simpa using ht0)
  have h2 : ContinuousAt (fun s : ℂ => P Q (t*s^2)) 1 :=
    pair_comp_cont Q hQ (fun s => t*s^2) (by fun_prop) (by simpa using ht0)
  have h3 : ContinuousAt (fun s : ℂ => P Q ((t*s)*(t*s))) 1 :=
    pair_comp_cont Q hQ (fun s => (t*s)*(t*s)) (by fun_prop)
      (by simpa using mul_ne_zero ht0 ht0)
  have h4a : ContinuousAt (fun s : ℂ => qPochhammerInf (Q*s) Q) 1 :=
    poch_comp_cont Q hQ (fun s => Q*s) (by fun_prop)
  have h4b : ContinuousAt (fun s : ℂ => qPochhammerInf (Q/s) Q) 1 :=
    poch_comp_cont Q hQ (fun s => Q/s)
      (continuousAt_const.div continuousAt_id one_ne_zero)
  have h4 : ContinuousAt (pochSym212 Q) 1 := by
    unfold pochSym212
    exact h4a.mul h4b
  have hconst : ContinuousAt (fun _ : ℂ => qPochhammerInf Q Q ^ 2) 1 :=
    continuousAt_const
  have hconsti : ContinuousAt (fun _ : ℂ => P Q t⁻¹) 1 := continuousAt_const
  have hn : ContinuousAt
      (fun s : ℂ => qPochhammerInf Q Q ^ 2 * P Q ((t*s)*(t*s)) *
        pochSym212 Q s ^ 2) 1 := (hconst.mul h3).mul (h4.pow 2)
  have hd : ContinuousAt
      (fun s : ℂ => P Q (t*s) * P Q (t*s) * P Q t⁻¹ * P Q (t*s^2)) 1 :=
    ((h1.mul h1).mul hconsti).mul h2
  have hd0 : P Q (t*1) * P Q (t*1) * P Q t⁻¹ * P Q (t*1^2) ≠ 0 := by
    simp only [one_pow, mul_one]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hP hP) hPi) hP
  exact hn.div hd hd0

private theorem cubic_DD (t : ℂ) (ht : ‖t‖ < 1) (ht0 : t ≠ 0) :
    DD (t^3) t 1 = t * (qPochhammerInfinity (t^3) (t^3))^9 /
      (qPochhammerInfinity t t)^3 := by
  let Q := t^3
  have hQ : ‖Q‖ < 1 := pow_disk t ht 3 (by decide)
  have hQ0 : Q ≠ 0 := pow_ne_zero 3 ht0
  have htpos := norm_pos_iff.mpr ht0
  have hl : ‖Q‖ < ‖t‖ := by
    dsimp [Q]
    rw [norm_pow]
    have h2 : ‖t‖^2 < 1 := pow_lt_one₀ (norm_nonneg t) ht (by decide)
    calc
      ‖t‖^3 = ‖t‖ * ‖t‖^2 := by ring
      _ < ‖t‖ * 1 := mul_lt_mul_of_pos_left h2 htpos
      _ = _ := mul_one _
  have hQt : Q / t = t^2 := by dsimp [Q]; field_simp [ht0] <;> ring
  have horb := orbit_annulus Q t hQ hQ0 hl ht
  have hiorb := orbit_avoid_inv212 Q t ht0 horb
  have hP := thetaPair_ne_zero212 Q t hQ hQ0 ht0 horb
  have hPi := thetaPair_ne_zero212 Q t⁻¹ hQ hQ0 (inv_ne_zero ht0) hiorb
  have hn1 := near_norm (f := fun s : ℂ => t*s) (by fun_prop)
    (l := ‖Q‖) (u := 1) (by simpa using hl) (by simpa using ht)
  have hn2 := near_norm (f := fun s : ℂ => t*s^2) (by fun_prop)
    (l := ‖Q‖) (u := 1) (by simpa using hl) (by simpa using ht)
  have hns := near_norm (f := fun s : ℂ => s) continuousAt_id
    (l := ‖Q‖) (u := ‖Q‖⁻¹)
    (by change ‖Q‖ < ‖(1:ℂ)‖; rw [norm_one]; exact hQ)
    (by change ‖(1:ℂ)‖ < ‖Q‖⁻¹; rw [norm_one]; exact inv_gt_one Q hQ hQ0)
  have he : DD Q t =ᶠ[𝓝[≠] (1 : ℂ)] fun s => -productLimit Q t s := by
    filter_upwards [hn1, hn2, hns, self_mem_nhdsWithin] with s h1 h2 hs hs1
    have hsne : s ≠ 1 := hs1
    have hs0 : s ≠ 0 := norm_pos_iff.mp ((norm_nonneg Q).trans_lt hs.1)
    have hx0 := mul_ne_zero ht0 hs0
    have hx := orbit_annulus Q (t*s) hQ hQ0 h1.1 h1.2
    have hxyz : (t*s)*(t*s)*t⁻¹ = t*s^2 := by field_simp [ht0] <;> ring
    have hxy : (t*s)*t⁻¹ = s := by field_simp [ht0] <;> ring
    have hyz : ∀ m : ℤ, (t*s)*t⁻¹ ≠ Q^m := by
      rw [hxy]
      exact orbit_between Q s hQ hQ0 hs.1 hs.2 hsne
    have hxyz' : ∀ m : ℤ, (t*s)*(t*s)*t⁻¹ ≠ Q^m := by
      rw [hxyz]
      exact orbit_annulus Q _ hQ hQ0 h2.1 h2.2
    have hadd := theta_addition212 Q (t*s) (t*s) t⁻¹ hQ hQ0
      hx0 hx0 (inv_ne_zero ht0) hx hx hiorb hyz hxyz'
    rw [hxyz, hxy, thetaLog_inv212 Q t hQ hQ0 ht0 horb,
      thetaPair_head212 Q s hQ] at hadd
    have hd := finite_difference Q t s hQ ht0 hs0 hQt hl ht h1.1 h1.2 h2.1 h2.2
    have hh : 2*T Q (t*s) - T Q t - T Q (t*s^2) =
        (s-1)^2 * productLimit Q t s := by
      unfold productLimit
      calc
        _ = 1 + T Q (t*s) + T Q (t*s) + (-1-T Q t) - T Q (t*s^2) := by ring
        _ = _ := hadd.trans (by ring)
    apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hsne))
    linear_combination hd - hh
  have hlim := DD_tendsto Q t hQ ht ht0
  have hlim' := ((productLimit_cont Q t hQ ht0 hP hPi).neg.tendsto).mono_left
    (show 𝓝[≠] (1:ℂ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
  have hlim'' := hlim'.congr' he.symm
  have hval := tendsto_nhds_unique hlim hlim''
  have hPt2 : P Q (t^2) = P Q t := by
    rw [← hQt]
    exact thetaPair_reflect212 Q t hQ0 ht0
  have hPinv := thetaPair_inv212 Q t hQ hQ0 ht0
  have hE : qPochhammerInf Q Q ≠ 0 := eulerPochhammerInfinity_ne_zero Q hQ
  have hEprod : qPochhammerInfinity t t = P Q t * qPochhammerInf Q Q := by
    unfold thetaPair212
    rw [hQt]
    exact RNotes.PartII.Chapter03.Entry_3_3_4.qPochhammerInfinity_mod_three t ht
  change DD Q t 1 = t * qPochhammerInfinity Q Q ^ 9 / (qPochhammerInfinity t t)^3
  rw [hval, hEprod]
  unfold productLimit pochSym212
  try simp only [Pi.neg_apply, one_pow, mul_one, div_one]
  rw [← pow_two, hPt2, hPinv]
  change -(_ / _) = t * (qPochhammerInf Q Q)^9 / _
  field_simp [ht0, hP, hE] <;> ring

private def weightTerm (t : ℂ) (n : ℕ) : ℂ :=
  (n+1 : ℂ)^2 * t^(n+1) / (1+t^(n+1)+t^(2*(n+1)))

private theorem weight_at_one (t : ℂ) (ht : ‖t‖ < 1) (n : ℕ) :
    dterm (t^3) t 1 n = weightTerm t n := by
  have hw : 1 - t^(n+1) ≠ 0 := denom_ne t ht n
  have hw3 : 1 - (t^(n+1))^3 ≠ 0 := by
    rw [← pow_mul, Nat.mul_comm (n+1) 3, pow_mul]
    exact denom_ne (t^3) (pow_disk t ht 3 (by decide)) n
  have hden : 1 + t^(n+1) + (t^(n+1))^2 ≠ 0 := by
    intro h
    apply hw3
    linear_combination (1-t^(n+1))*h
  unfold dterm weightTerm geomInv geom
  simp only [inv_one, one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, mul_one]
  have hpow2 : (t^2)^(n+1) = (t^(n+1))^2 := by
    rw [← pow_mul, Nat.mul_comm 2 (n+1), pow_mul]
  have hpow3 : (t^3)^(n+1) = (t^(n+1))^3 := by
    rw [← pow_mul, Nat.mul_comm 3 (n+1), pow_mul]
  have hpow4 : t^(2*(n+1)) = (t^(n+1))^2 := by
    rw [Nat.mul_comm 2 (n+1), pow_mul]
  rw [hpow2, hpow3, hpow4]
  field_simp [hw3, hden] <;> ring

private theorem cubic_lambert (t : ℂ) (ht : ‖t‖ < 1) (ht0 : t ≠ 0) :
    (∑' n : ℕ, weightTerm t n) =
      t * qPochhammerInfinity (t^3) (t^3)^9 / (qPochhammerInfinity t t)^3 := by
  calc
    _ = DD (t^3) t 1 := tsum_congr (fun n => (weight_at_one t ht n).symm)
    _ = _ := cubic_DD t ht ht0

-- The logarithm of the original product and its integral.
private theorem root_primitive : IsPrimitiveRoot RNotes.PartI.Chapter14.omega 3 := by
  unfold RNotes.PartI.Chapter14.omega
  simpa using Complex.isPrimitiveRoot_exp 3 (by decide)

private theorem root_norm : ‖RNotes.PartI.Chapter14.omega‖ = 1 :=
  root_primitive.norm'_eq_one (by decide)

private theorem root_sum : 1 + RNotes.PartI.Chapter14.omega +
    RNotes.PartI.Chapter14.omega^2 = 0 := by
  have h3 := root_primitive.pow_eq_one
  have hne : RNotes.PartI.Chapter14.omega ≠ 1 := by
    intro he
    have h := root_primitive.dvd_of_pow_eq_one 1 (by simpa [he])
    norm_num at h
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [mul_zero]
  linear_combination h3

private def factor (a : ℂ) (n : ℕ) (z : ℂ) : ℂ := 1-z^(n+1)*a

private def logTerm (n : ℕ) (t : ℝ) : ℂ :=
  (n+1 : ℂ) * (Complex.log (factor RNotes.PartI.Chapter14.omega n t) -
    Complex.log (factor (RNotes.PartI.Chapter14.omega^2) n t))

private def dlogTerm (n : ℕ) (t : ℝ) : ℂ :=
  -(RNotes.PartI.Chapter14.omega-RNotes.PartI.Chapter14.omega^2) *
    ((n+1 : ℂ)^2 * (t:ℂ)^n /
      (1+(t:ℂ)^(n+1)+(t:ℂ)^(2*(n+1))))

private theorem factor_slit (a z : ℂ) (ha : ‖a‖ = 1) (hz : ‖z‖ < 1) (n : ℕ) :
    factor a n z ∈ Complex.slitPlane := by
  have hn : ‖z^(n+1)*a‖ < 1 := by
    rw [norm_mul, ha, mul_one]
    exact pow_disk z hz _ (by omega)
  have hp : 0 < (factor a n z).re := by
    unfold factor
    rw [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm (z^(n+1)*a)]
  exact Or.inl hp

private theorem dlog_deriv (n : ℕ) (t : ℝ) (ht : |t| < 1) :
    HasDerivAt (logTerm n) (dlogTerm n t) t := by
  let w := RNotes.PartI.Chapter14.omega
  have ht' : ‖(t : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using ht
  have hw2 : ‖w^2‖ = 1 := by rw [norm_pow, root_norm, one_pow]
  have hf (a : ℂ) (ha : ‖a‖ = 1) :
      HasDerivAt (fun z : ℂ => Complex.log (factor a n z))
        (-(n+1 : ℂ) * (t:ℂ)^n * a / factor a n t) (t:ℂ) := by
    have hp := ((hasDerivAt_const (t:ℂ) (1:ℂ)).sub
      (((hasDerivAt_id (t:ℂ)).pow (n+1)).mul_const a))
    have h := hp.clog (factor_slit a t ha ht' n)
    convert h using 1 <;> (try rfl) <;> simp [factor, Nat.cast_add, Nat.cast_one] <;> ring
  have hd := (((hf w root_norm).sub (hf (w^2) hw2)).const_mul (n+1:ℂ)).comp_ofReal
  have h1 : factor w n t ≠ 0 := Complex.slitPlane_ne_zero (factor_slit w t root_norm ht' n)
  have h2 : factor (w^2) n t ≠ 0 := Complex.slitPlane_ne_zero (factor_slit _ t hw2 ht' n)
  have h3 : w^3=1 := root_primitive.pow_eq_one
  have hsum : 1+w+w^2=0 := root_sum
  have hp : factor w n t * factor (w^2) n t =
      1+(t:ℂ)^(n+1)+(t:ℂ)^(2*(n+1)) := by
    unfold factor
    rw [Nat.mul_comm 2 (n+1), pow_mul]
    have h4 : w*w^2=1 := by rw [← pow_succ', h3]
    linear_combination -((t:ℂ)^(n+1))*hsum + ((t:ℂ)^(n+1))^2*h4
  have he : dlogTerm n t =
      (n+1 : ℂ) * (-(n+1 : ℂ) * (t:ℂ)^n * w / factor w n t -
        -(n+1 : ℂ) * (t:ℂ)^n * w^2 / factor (w^2) n t) := by
    change -(w-w^2) * ((n+1 : ℂ)^2 * (t:ℂ)^n /
      (1+(t:ℂ)^(n+1)+(t:ℂ)^(2*(n+1)))) = _
    rw [← hp]
    field_simp [h1,h2] <;> unfold factor <;> ring
  rw [he]
  exact hd

private theorem dlog_bound (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 q) :
    ‖dlogTerm n t‖ ≤ ‖RNotes.PartI.Chapter14.omega-RNotes.PartI.Chapter14.omega^2‖ *
      ((n+1 : ℝ)^2 * q^n) := by
  have hden : (1 : ℝ) ≤ 1+t^(n+1)+t^(2*(n+1)) := by
    have := pow_nonneg ht.1 (n+1)
    have := pow_nonneg ht.1 (2*(n+1))
    linarith
  have hnorm : ‖(1:ℂ)+(t:ℂ)^(n+1)+(t:ℂ)^(2*(n+1))‖ =
      1+t^(n+1)+t^(2*(n+1)) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_one,
      ← Complex.ofReal_add, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ 1+t^(n+1)+t^(2*(n+1)))]
  have hc : ‖(n+1 : ℂ)‖ = (n+1 : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (n+1)
  unfold dlogTerm
  rw [norm_mul, norm_neg, norm_div, norm_mul, norm_pow, norm_pow, hnorm, hc]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ (n+1 : ℝ)^2 * t^n :=
      div_le_self (mul_nonneg (sq_nonneg (n+1 : ℝ)) (pow_nonneg ht.1 n)) hden
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 n) (sq_nonneg (n+1 : ℝ))

private theorem dlog_contOn (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    ContinuousOn (dlogTerm n) (Icc 0 q) := by
  have hnum : ContinuousOn (fun t : ℝ => (n+1 : ℂ)^2 * (t:ℂ)^n) (Icc 0 q) := by
    fun_prop
  have hden : ContinuousOn (fun t : ℝ => 1+(t:ℂ)^(n+1)+(t:ℂ)^(2*(n+1)))
      (Icc 0 q) := by fun_prop
  have hd0 : ∀ t ∈ Icc 0 q, (1:ℂ)+(t:ℂ)^(n+1)+(t:ℂ)^(2*(n+1)) ≠ 0 := by
    intro t ht
    have he : (0:ℝ) < 1+t^(n+1)+t^(2*(n+1)) := by
      have := pow_nonneg ht.1 (n+1)
      have := pow_nonneg ht.1 (2*(n+1))
      linarith
    exact_mod_cast (ne_of_gt he)
  have hc : ContinuousOn
      (fun _ : ℝ => -(RNotes.PartI.Chapter14.omega-RNotes.PartI.Chapter14.omega^2))
      (Icc 0 q) := continuousOn_const
  exact hc.mul (hnum.div hden hd0)

private theorem log_integral (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    (∫ t in (0:ℝ)..q, dlogTerm n t) = logTerm n q := by
  have hd : ∀ t ∈ uIcc (0:ℝ) q, HasDerivAt (logTerm n) (dlogTerm n t) t := by
    intro t ht
    rw [uIcc_of_le hq.le] at ht
    exact dlog_deriv n t (by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt hq1)
  have hi : IntervalIntegrable (dlogTerm n) volume 0 q := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hq.le] using dlog_contOn q hq hq1 n
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [logTerm, factor, zero_pow (show n+1 ≠ 0 by omega)]

private def major (q : ℝ) (n : ℕ) : ℝ :=
  ‖RNotes.PartI.Chapter14.omega-RNotes.PartI.Chapter14.omega^2‖ *
    ((n+1 : ℝ)^2 * q^n)

private theorem major_summable (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    Summable (major q) := by
  have hs : Summable (fun n : ℕ => (n : ℝ)^2 * q^n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (by rwa [Real.norm_eq_abs, abs_of_pos hq])
  have hs' : Summable (fun n : ℕ => (n+1 : ℝ)^2*q^(n+1)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).2 hs
  unfold major
  have hh : Summable (fun n : ℕ => (n+1 : ℝ)^2 * q^n) := by
    apply (hs'.div_const q).congr
    intro n
    change ((n+1 : ℝ)^2 * q^(n+1)) / q = (n+1 : ℝ)^2 * q^n
    rw [pow_succ q n]
    field_simp [ne_of_gt hq]
  exact hh.mul_left _

private theorem log_summable (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    Summable (fun n : ℕ => logTerm n q) := by
  apply ((major_summable q hq hq1).mul_right q).of_norm_bounded
  intro n
  rw [← log_integral q hq hq1 n]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := q) (C := major q n) (f := dlogTerm n) (by
      intro t ht
      rw [uIoc_of_le hq.le] at ht
      exact dlog_bound q hq hq1 n t ⟨ht.1.le,ht.2⟩)
  simpa [abs_of_pos hq] using hb

private theorem dlog_eval (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    (∑' n : ℕ, dlogTerm n t) =
      -(RNotes.PartI.Chapter14.omega-RNotes.PartI.Chapter14.omega^2) *
        (fMinus (t^3) ^ 9 / fMinus t ^ 3) := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht
  have hnorm : ‖(t:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] using ht1
  have h := cubic_lambert (t:ℂ) hnorm ht0
  have hfun : (fun n : ℕ => dlogTerm n t) = fun n : ℕ =>
      (-(RNotes.PartI.Chapter14.omega-RNotes.PartI.Chapter14.omega^2)/(t:ℂ)) *
        weightTerm t n := by
    funext n
    unfold dlogTerm weightTerm
    rw [pow_succ (t:ℂ) n]
    field_simp [ht0] <;> ring
  rw [hfun, tsum_mul_left, h]
  unfold fMinus
  push_cast
  field_simp [ht0] <;> ring

private theorem exp_logTerm (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    Complex.exp (logTerm n q) =
      (factor RNotes.PartI.Chapter14.omega n q /
       factor (RNotes.PartI.Chapter14.omega^2) n q)^(n+1) := by
  have hq' : ‖(q:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq] using hq1
  have h2 : ‖RNotes.PartI.Chapter14.omega^2‖ = 1 := by rw [norm_pow, root_norm,one_pow]
  have hn1 := Complex.slitPlane_ne_zero (factor_slit _ _ root_norm hq' n)
  have hn2 := Complex.slitPlane_ne_zero (factor_slit _ _ h2 hq' n)
  unfold logTerm
  rw [← Nat.cast_one, ← Nat.cast_add, Complex.exp_nat_mul,
    Complex.exp_sub, Complex.exp_log hn1, Complex.exp_log hn2]

private theorem integral_series (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    (∑' n : ℕ, logTerm n q) =
      -(RNotes.PartI.Chapter14.omega-RNotes.PartI.Chapter14.omega^2) *
        ∫ t in (0:ℝ)..q, fMinus (t^3)^9/fMinus t^3 := by
  let μ := volume.restrict (Ioc 0 q)
  have hint (n : ℕ) : Integrable (dlogTerm n) μ := by
    have hi : IntervalIntegrable (dlogTerm n) volume 0 q := by
      apply ContinuousOn.intervalIntegrable
      simpa only [uIcc_of_le hq.le] using dlog_contOn q hq hq1 n
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hq.le).1 hi
  have hmajor := major_summable q hq hq1
  have hnormint : Summable (fun n : ℕ => ∫ t, ‖dlogTerm n t‖ ∂μ) := by
    apply (hmajor.mul_right q).of_nonneg_of_le
    · intro n
      exact integral_nonneg (fun _ => norm_nonneg _)
    · intro n
      change (∫ t in Ioc 0 q, ‖dlogTerm n t‖) ≤ major q n * q
      rw [← intervalIntegral.integral_of_le hq.le]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0:ℝ)) (b := q) (C := major q n) (f := fun t => ‖dlogTerm n t‖) (by
          intro t ht
          rw [uIoc_of_le hq.le] at ht
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact dlog_bound q hq hq1 n t ⟨ht.1.le,ht.2⟩)
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hq] at hb
      exact (le_abs_self _).trans hb
  have hsum := integral_tsum_of_summable_integral_norm hint hnormint
  have hlog : (∑' n : ℕ, ∫ t, dlogTerm n t ∂μ) = ∑' n : ℕ, logTerm n q := by
    apply tsum_congr
    intro n
    change (∫ t in Ioc 0 q, dlogTerm n t) = _
    rw [← intervalIntegral.integral_of_le hq.le, log_integral q hq hq1 n]
  rw [hlog] at hsum
  rw [hsum]
  have hEq : (fun t : ℝ => ∑' n : ℕ, dlogTerm n t) =ᵐ[μ]
      fun t => -(RNotes.PartI.Chapter14.omega-RNotes.PartI.Chapter14.omega^2) *
        (fMinus (t^3)^9/fMinus t^3) := by
    apply (ae_restrict_iff' measurableSet_Ioc).2
    filter_upwards with t ht
    exact dlog_eval t ht.1 (ht.2.trans_lt hq1)
  rw [integral_congr_ae hEq, MeasureTheory.integral_const_mul]
  change _ = _ * (∫ t in (0:ℝ)..q, fMinus (t^3)^9/fMinus t^3)
  rw [intervalIntegral.integral_of_le hq.le]


/-- Entry 14.3.7: `entry_14_3_7` holds for all parameters. -/
theorem entry_14_3_7 (q : ℝ) : RNotes.PartI.Chapter14.entry_14_3_7 q := by
  unfold RNotes.PartI.Chapter14.entry_14_3_7
  rintro ⟨hq, hq1⟩
  have hs := log_summable q hq hq1
  have hp0 : HasProd (fun n : ℕ => Complex.exp (logTerm n q))
      (Complex.exp (∑' n : ℕ, logTerm n q)) := hs.hasSum.cexp
  have he : (fun n : ℕ => Complex.exp (logTerm n q)) =
      (fun n : ℕ => (factor RNotes.PartI.Chapter14.omega n q /
        factor (RNotes.PartI.Chapter14.omega^2) n q)^(n+1)) :=
    funext (exp_logTerm q hq hq1)
  have hp : HasProd (fun n : ℕ =>
      (factor RNotes.PartI.Chapter14.omega n q /
        factor (RNotes.PartI.Chapter14.omega^2) n q)^(n+1))
      (Complex.exp (∑' n : ℕ, logTerm n q)) := by
    rw [← he]
    exact hp0
  change (∏' n : ℕ, (factor RNotes.PartI.Chapter14.omega n q /
      factor (RNotes.PartI.Chapter14.omega^2) n q)^(n+1)) = _
  rw [hp.tprod_eq, integral_series q hq hq1]

/-- The weighted quotient in Entry 14.3.7 has nonzero denominators and
is a genuinely convergent product.  This exposes the admissibility evidence
already used in the proof of the entry. -/
theorem entry_14_3_7_product_conditions (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    (∀ n : ℕ, 1 - (q : ℂ) ^ (n + 1) * RNotes.PartI.Chapter14.omega ^ 2 ≠ 0) ∧
    Multipliable (fun n : ℕ =>
      ((1 - (q : ℂ) ^ (n + 1) * RNotes.PartI.Chapter14.omega) /
        (1 - (q : ℂ) ^ (n + 1) * RNotes.PartI.Chapter14.omega ^ 2)) ^ (n + 1)) := by
  have hq' : ‖(q : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] using hq1
  have h2 : ‖RNotes.PartI.Chapter14.omega ^ 2‖ = 1 := by
    rw [norm_pow, root_norm, one_pow]
  constructor
  · intro n
    change factor (RNotes.PartI.Chapter14.omega ^ 2) n (q : ℂ) ≠ 0
    exact Complex.slitPlane_ne_zero (factor_slit _ _ h2 hq' n)
  · change Multipliable (fun n : ℕ =>
      (factor RNotes.PartI.Chapter14.omega n q /
        factor (RNotes.PartI.Chapter14.omega ^ 2) n q) ^ (n + 1))
    have hs := log_summable q hq hq1
    have hp : HasProd (fun n : ℕ => Complex.exp (logTerm n q))
        (Complex.exp (∑' n : ℕ, logTerm n q)) := hs.hasSum.cexp
    have he : (fun n : ℕ => Complex.exp (logTerm n q)) =
        (fun n : ℕ => (factor RNotes.PartI.Chapter14.omega n q /
          factor (RNotes.PartI.Chapter14.omega ^ 2) n q) ^ (n + 1)) :=
      funext (exp_logTerm q hq hq1)
    rw [← he]
    exact hp.multipliable


end

end RNotes.PartI.Chapter14.Entry_14_3_7


