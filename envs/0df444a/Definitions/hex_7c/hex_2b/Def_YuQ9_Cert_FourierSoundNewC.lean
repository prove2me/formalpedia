-- Prove2me | Definitions.hex_7c.hex_2b.Def_YuQ9_Cert_FourierSoundNewC
-- name    : YuQ9_Cert_FourierSoundNewC
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T12:20:44.61756+00:00
-- url     : https://prove2.me/theorems/7c2bcadb-82bc-5e1f-af24-49d2ab8ed5a5
-- title:
--   Upstream lift: YuQ9.Cert.FourierSoundNewC
-- statement:
--   Verbatim lift of the upstream file YuQ9.Cert.FourierSoundNewC from the symmetric-q-stability-lean Lean 4 release (arXiv:2612.11578). The file states: On `[0, ∞)`, `1 - x² / 6 ≤ sincReal x ≤ 1`. -/ The card preserves the upstream text exactly, with only the import lines rewritten to the platform's card module names.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast
import Definitions.hex_74.hex_78.Def_YuHalf_Check2_Reg4_Common
import Definitions.hex_51.hex_fc.Def_YuQ9_Cert_Base97EvalRows
import Definitions.hex_c2.hex_09.Def_YuQ9_Cert_FourierSoundCore
import Definitions.hex_7a.hex_29.Def_YuQ9_Fourier_NewCAuxClean
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.MetricSpace.Pseudo.Defs


/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
/-
Copyright (c) 2026 YuQ9 Formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Soundness of `cos2pi` (Proposition 4.2) and `NEW_c` (`gTildeB`, `gAbB`,
`iExpTotAbUb`, `iBodyAbUb`).
-/

set_option autoImplicit false

namespace YuQ9.Cert.FourierSound

open scoped BigOperators Topology
open MeasureTheory Set Filter
open YuHalf.Cert YuQ9.Cert.FourierEval YuQ9.Fourier QStab

private lemma Bmem_hull_mem {a b : B} {x y z : ℝ} (ha : Bmem a x) (hb : Bmem b y)
    (h1 : x ≤ z) (h2 : z ≤ y) : Bmem (B.hull a b) z :=
  Bmem_hull ha hb ⟨(min_le_left x y).trans h1, h2.trans (le_max_right x y)⟩

private lemma continuous_sincReal : Continuous sincReal := by
  have heq : sincReal = Real.sinc := funext fun x => by
    unfold sincReal Real.sinc; rfl
  rw [heq]; exact Real.continuous_sinc

private lemma Bmem_bsel {c : Bool} {a b : B} {x : ℝ}
    (ht : c = true → Bmem a x) (hf : c = false → Bmem b x) : Bmem (bsel c a b) x := by
  cases c <;> simp only [bsel]
  · exact hf rfl
  · exact ht rfl

private lemma Bmem_badB (x : ℝ) : Bmem badB x := fun h => by cases h

private lemma Bmem_ofNat' (n : ℕ) : Bmem (B.ofInt (Int.ofNat n)) (n : ℝ) := by
  have h := Bmem_ofInt (Int.ofNat n)
  have heq : ((Int.ofNat n : ℤ) : ℝ) = (n : ℝ) := by simp
  rwa [heq] at h

private lemma maxUb_ok_parts' {a b : B} (h : (maxUb a b).ok = true) :
    a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp h

private lemma maxUb_ubOf_ge_left {a b : B} (h : (maxUb a b).ok = true) :
    a.ubOf ≤ (maxUb a b).ubOf := by
  unfold maxUb at h ⊢
  rw [(B.upperBall_spec (B.max a b)).2.2]
  exact (le_max_left a.ubOf b.ubOf).trans
    ((Bin_iff_Icc _ _).mp (Bmem_max (Bmem_ubOf a) (Bmem_ubOf b) h)).2

private lemma maxUb_ubOf_ge_right {a b : B} (h : (maxUb a b).ok = true) :
    b.ubOf ≤ (maxUb a b).ubOf := by
  unfold maxUb at h ⊢
  rw [(B.upperBall_spec (B.max a b)).2.2]
  exact (le_max_right a.ubOf b.ubOf).trans
    ((Bin_iff_Icc _ _).mp (Bmem_max (Bmem_ubOf a) (Bmem_ubOf b) h)).2

private lemma qPos_of_gt {a b : QPair} (ha : qPos a = true) (hlt : qLt a b = true) :
    qPos b = true := by
  obtain ⟨_, ha0⟩ := qPos_sound ha
  obtain ⟨_, hbok, hltR⟩ := qLt_sound hlt
  have hb_pos : 0 < ratReal b := ha0.trans hltR
  have hdb : (0 : ℝ) < (b.2 : ℝ) := qOk_pos_cast hbok
  have hb1 : (0 : ℝ) < (b.1 : ℝ) := (div_pos_iff_of_pos_right hdb).mp hb_pos
  have hbi : (0 : ℤ) < b.1 := by exact_mod_cast hb1
  unfold qPos intLt
  rw [band_eq_true_iff]
  exact ⟨hbok, decide_eq_true hbi⟩

private lemma bsel_ok_eq' (c : Bool) (x y : B) (k : Bool) (hx : x.ok = k) (hy : y.ok = k) :
    (bsel c x y).ok = k := by cases c <;> simp [bsel, hx, hy]

private lemma B_mul_ok_of {a b : B} (ha : a.ok = true) (hb : b.ok = true) :
    (B.mul a b).ok = true := by
  have hmk : ∀ (m r : ℕ) (k : Bool), (B.mk m r k).ok = k := fun _ _ _ => rfl
  have hf : ∀ (lo hi : ℕ) (k : Bool), (B.fromNonnegBounds lo hi k).ok = k :=
    fun _ _ _ => by unfold B.fromNonnegBounds; exact rfl
  have h1 : ∀ k, (B.mulR a b k).ok = k := fun k => by unfold B.mulR; exact hmk _ _ k
  have h2 : ∀ k, (B.mulNonnegR a b k).ok = k := fun k => by
    unfold B.mulNonnegR; exact bsel_ok_eq' _ _ _ k (hmk _ _ k) (hf _ _ k)
  unfold B.mul
  rw [bsel_ok_eq' _ _ _ (band a.ok b.ok) (h2 _) (h1 _), ha, hb]; rfl

private lemma B_absMax_sound {a : B} {x : ℝ} (hx : Bmem a x) (hok : a.absMax.ok = true) :
    |x| ≤ a.absMax.ubOf := by
  have ha_ok : a.ok = true := by
    have heq : a.absMax.ok = a.ok := (B.absMax_spec (Bin_lbOf a)).1
    rwa [heq] at hok
  have hs := B.absMax_spec (hx ha_ok)
  unfold B.ubOf
  rw [hs.2.1, add_zero]
  exact hs.2.2.2

private lemma BUb_double {a : B} {x : ℝ} (ha : BUb a x) :
    BUb (B.scalePow2 a 1) (2 * x) := by
  intro hok
  have hsp : (B.scalePow2 a 1).ok = a.ok := by
    unfold B.scalePow2; exact rfl
  have ha_ok : a.ok = true := by rwa [hsp] at hok
  have h1 := ((Bin_iff_Icc _ _).mp (Bmem_double (Bmem_ubOf a) hok)).2
  linarith [ha ha_ok]

private lemma BUb_neg {a : B} {x : ℝ} (ha : BLb a x) : BUb (B.neg a) (-x) := by
  intro hok
  have ha_ok : a.ok = true := by unfold B.neg at hok; exact hok
  have hmem := ((Bin_iff_Icc _ _).mp (Bmem_neg (Bmem_lbOf a) hok)).2
  linarith [ha ha_ok]

/-! ## 1. `cos2pi` (Proposition 4.2) Primitives -/

theorem Bmem_cos2piPminB {bLoB vLoB : B} {bLo vLo : ℝ}
    (hb : Bmem bLoB bLo) (hv : Bmem vLoB vLo) :
    Bmem (cos2piPminB bLoB vLoB) (1 - 2 * Real.pi ^ 2 * (1 - (bLo + vLo))) :=
  Bmem_sub Bmem_one (Bmem_mul Bmem_twoPiSqB (Bmem_sub Bmem_one (Bmem_add hb hv)))

theorem Bmem_cos2piGkPtB {vLoB uB : B} {vLo u : ℝ} {k : ℕ}
    (hv : Bmem vLoB vLo) (hu : Bmem uB u) :
    Bmem (cos2piGkPtB vLoB k uB) (G_k vLo k u) := by
  unfold cos2piGkPtB
  refine Bmem_bsel (fun _ => ?_) (fun _ => Bmem_badB _)
  refine Bmem_bsel (fun _ => ?_) (fun _ => Bmem_badB _)
  have hmul : Bmem (B.sqrt (B.div uB (B.ofInt (Int.ofNat k)))) (Real.sqrt (u / k)) :=
    Bmem_sqrt (Bmem_div hu (Bmem_ofNat' k))
  have hcos : Bmem (B.neg (B.cos2pi (B.sqrt (B.div uB (B.ofInt (Int.ofNat k))))))
      (-Real.cos (2 * Real.pi * Real.sqrt (u / k))) :=
    Bmem_neg (Bmem_cos2pi hmul)
  have hrem : Bmem (B.max (B.sub vLoB uB) B.zero) (max (vLo - u) 0) :=
    Bmem_max (Bmem_sub hv hu) Bmem_zero
  have hexp : Bmem (B.exp (B.neg (B.mul twoPiSqB (B.max (B.sub vLoB uB) B.zero))))
      (Real.exp (-(2 * Real.pi ^ 2 * max 0 (vLo - u)))) := by
    have h := Bmem_exp (Bmem_neg (Bmem_mul Bmem_twoPiSqB hrem))
    rwa [max_comm (vLo - u) 0] at h
  unfold G_k
  exact Bmem_mul (Bmem_powNat hcos k) hexp

theorem BUb_cos2piGkPanelUb {vLoB taB tbB : B} {vLo ta tb U : ℝ} {k : ℕ}
    (hv : Bmem vLoB vLo) (hta : Bmem taB ta) (htb : Bmem tbB tb)
    (hta_ge : (k : ℝ) / 4 ≤ ta) (hU_lo : ta ≤ U) (hU_hi : U ≤ tb)
    (htb_lt : tb < 9 * (k : ℝ) / 16) (htb_V : tb ≤ vLo) :
    BUb (cos2piGkPanelUb vLoB k taB tbB) (G_k vLo k U) := by
  unfold cos2piGkPanelUb
  refine BUb_bsel (fun hc => ?_) (fun _ => BUb_badB _)
  refine BUb_bsel (fun _ => ?_) (fun _ => BUb_badB _)
  have hk : 0 < k := Nat.blt_eq.mp (band_eq_true_iff.mp hc).1
  have hbound := G_k_panel_le_region2 hk hta_ge hU_lo hU_hi htb_lt htb_V
  have hrem_eq : max (vLo - tb) 0 = vLo - tb := max_eq_left (sub_nonneg.mpr htb_V)
  have hsqrt : Bmem (B.sqrt (B.div taB (B.ofInt (Int.ofNat k)))) (Real.sqrt (ta / k)) :=
    Bmem_sqrt (Bmem_div hta (Bmem_ofNat' k))
  have hcos : Bmem (B.neg (B.cos2pi (B.sqrt (B.div taB (B.ofInt (Int.ofNat k))))))
      (-Real.cos (2 * Real.pi * Real.sqrt (ta / k))) :=
    Bmem_neg (Bmem_cos2pi hsqrt)
  have hrem : Bmem (B.max (B.sub vLoB tbB) B.zero) (vLo - tb) := by
    have h := Bmem_max (Bmem_sub hv htb) Bmem_zero
    rwa [hrem_eq] at h
  have hexp : Bmem (B.exp (B.neg (B.mul twoPiSqB (B.max (B.sub vLoB tbB) B.zero))))
      (Real.exp (-(2 * Real.pi ^ 2 * (vLo - tb)))) :=
    Bmem_exp (Bmem_neg (Bmem_mul Bmem_twoPiSqB hrem))
  exact BUb_mono hbound (BUb_upperBall (BUb_of_Bmem (Bmem_mul (Bmem_powNat hcos k) hexp)))

/-! ## 2. `NEW_c` Boxcar-Averaged Primitives -/

theorem Bmem_gTildeB {sigB mB : B} {σ m : ℝ} (hσ : Bmem sigB σ) (hm : Bmem mB m) :
    Bmem (gTildeB sigB mB) (G_tilde σ m) := by
  unfold gTildeB G_tilde stdNormalPdf
  have hz := Bmem_div hm hσ
  have hphi : Bmem (B.mul invSqrt2PiB (B.exp (B.neg (B.scalePow2 (B.sq (B.div mB sigB)) (-1)))))
      (1 / Real.sqrt (2 * Real.pi) * Real.exp (-((m / σ) ^ 2 / 2))) :=
    Bmem_mul Bmem_invSqrt2PiB (Bmem_exp (Bmem_neg (Bmem_half (Bmem_sq hz))))
  have hphi' : 1 / Real.sqrt (2 * Real.pi) * Real.exp (-((m / σ) ^ 2 / 2)) =
      Real.exp (-((m / σ) ^ 2) / 2) / Real.sqrt (2 * Real.pi) := by
    rw [neg_div, one_div_mul_eq_div]
  rw [hphi'] at hphi
  have hpn := Bmem_PhiNeg hz
  exact Bmem_sub (Bmem_mul (Bmem_mul hσ hm) hphi)
    (Bmem_mul (Bmem_add (Bmem_sq hm) (Bmem_sq hσ)) hpn)

theorem Bmem_gAbB {aB bB sigB : B} {a b σ : ℝ}
    (ha : Bmem aB a) (hb : Bmem bB b) (hσ : Bmem sigB σ) :
    Bmem (gAbB aB bB sigB) ((G_tilde σ b - G_tilde σ a) / (b - a)) := by
  unfold gAbB
  exact Bmem_div (Bmem_sub (Bmem_gTildeB hσ hb) (Bmem_gTildeB hσ ha)) (Bmem_sub hb ha)

theorem BUb_iExpTotAbUb {tB alphaB widthB : B} {T α a b : ℝ}
    (hT_pos : 0 < T) (hα_pos : 0 < α) (hab : a < b)
    (hT : BLb tB T) (hα : BLb alphaB α) (hw : BLb widthB (b - a)) :
    BUb (iExpTotAbUb tB alphaB widthB)
      ((4 / Real.pi) * ∫ t in Ioi T, |K_ab a b t| * Real.exp (-(α * t ^ 2) / 2)) := by
  unfold iExpTotAbUb
  cases hc : band (band (B.pos tB) (B.pos alphaB)) (B.pos widthB) <;> simp only [bsel]
  · exact BUb_badB _
  · obtain ⟨h1, hpw⟩ := band_eq_true_iff.mp hc
    obtain ⟨hpt, hpa⟩ := band_eq_true_iff.mp h1
    obtain ⟨ht_ok, htLo_pos⟩ := B_pos_ok hpt
    obtain ⟨hα_ok, hαLo_pos⟩ := B_pos_ok hpa
    obtain ⟨hw_ok, hwLo_pos⟩ := B_pos_ok hpw
    have htLo_le : tB.lbOf ≤ T := hT ht_ok
    have hαLo_le : alphaB.lbOf ≤ α := hα hα_ok
    have hwLo_le : widthB.lbOf ≤ b - a := hw hw_ok
    have hbase := I_exp_tot_ab_le hab hT_pos hα_pos
    have hb1_le : min (2 * I_exp T α) ((8 / (Real.pi * (b - a))) * Real.exp (-(α * T ^ 2) / 2) *
        min (1 / (α * T ^ 4)) (1 / (2 * T ^ 2))) ≤ 2 * I_exp T α := min_le_left _ _
    have hb1 : BUb (B.scalePow2 (iExpUb tB alphaB) 1)
        ((4 / Real.pi) * ∫ t in Ioi T, |K_ab a b t| * Real.exp (-(α * t ^ 2) / 2)) :=
      BUb_mono (hbase.trans hb1_le) (BUb_double (BUb_iExpUb_lb hT hα))
    simp only [B.withStrict_eq]
    have htLoB := Bmem_lowerBall_lbOf tB
    have hαLoB := Bmem_lowerBall_lbOf alphaB
    have hsq_le : tB.lbOf ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ htLo_pos.le htLo_le 2
    have h4_le : tB.lbOf ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ htLo_pos.le htLo_le 4
    have hexp_le : Real.exp (-(α * T ^ 2) / 2) ≤ Real.exp (-(alphaB.lbOf * tB.lbOf ^ 2) / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have : alphaB.lbOf * tB.lbOf ^ 2 ≤ α * T ^ 2 :=
        mul_le_mul hαLo_le hsq_le (sq_nonneg _) hα_pos.le
      linarith
    have hpref_le : 8 / (Real.pi * (b - a)) ≤ 8 / (Real.pi * widthB.lbOf) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hwLo_le Real.pi_pos.le)
    have hf1_le : 1 / (α * T ^ 4) ≤ 1 / (alphaB.lbOf * tB.lbOf ^ 4) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul hαLo_le h4_le (by positivity) hα_pos.le)
    have hf2_le : 1 / (2 * T ^ 2) ≤ 1 / (2 * tB.lbOf ^ 2) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have ht2B := Bmem_sq htLoB
    have heTailB := Bmem_exp (Bmem_neg (Bmem_half (Bmem_mul hαLoB ht2B)))
    have hf1B : Bmem (B.inv (B.mul alphaB.lowerBall (B.sq (B.sq tB.lowerBall))))
        (1 / (alphaB.lbOf * tB.lbOf ^ 4)) := by
      have h := Bmem_sq ht2B
      rw [show (tB.lbOf ^ 2) ^ 2 = tB.lbOf ^ 4 by ring] at h
      simpa [one_div] using Bmem_inv (Bmem_mul hαLoB h)
    have hf2B : Bmem (B.inv (B.scalePow2 (B.sq tB.lowerBall) 1)) (1 / (2 * tB.lbOf ^ 2)) := by
      simpa [one_div] using Bmem_inv (Bmem_double ht2B)
    set fMinB := bestUb (B.inv (B.mul alphaB.lowerBall (B.sq (B.sq tB.lowerBall))))
      (B.inv (B.scalePow2 (B.sq tB.lowerBall) 1))
    have hfMin : BUb fMinB (min (1 / (α * T ^ 4)) (1 / (2 * T ^ 2))) :=
      BUb_bestUb
        (BUb_mono ((min_le_left _ _).trans hf1_le) (BUb_of_Bmem hf1B))
        (BUb_mono ((min_le_right _ _).trans hf2_le) (BUb_of_Bmem hf2B))
    have hprefB : Bmem (B.div B.eight (B.mul B.piBall widthB)) (8 / (Real.pi * widthB.lbOf)) :=
      Bmem_div Bmem_eight (Bmem_mul Bmem_piBall (Bmem_lbOf widthB))
    have hb2 : BUb (B.mul (B.div B.eight (B.mul B.piBall widthB))
        (B.mul (B.exp (B.neg (B.scalePow2 (B.mul alphaB.lowerBall (B.sq tB.lowerBall)) (-1))))
          fMinB))
        ((4 / Real.pi) * ∫ t in Ioi T, |K_ab a b t| * Real.exp (-(α * t ^ 2) / 2)) := by
      intro hok
      obtain ⟨_, h2_ok⟩ := B_mul_ok_parts hok
      obtain ⟨_, hf_ok⟩ := B_mul_ok_parts h2_ok
      have hf_nn : 0 ≤ min (1 / (α * T ^ 4)) (1 / (2 * T ^ 2)) := le_min (by positivity) (by positivity)
      have hf_le := hfMin hf_ok
      have hreal : (4 / Real.pi) * ∫ t in Ioi T, |K_ab a b t| * Real.exp (-(α * t ^ 2) / 2) ≤
          (8 / (Real.pi * widthB.lbOf)) *
            (Real.exp (-(alphaB.lbOf * tB.lbOf ^ 2) / 2) * fMinB.ubOf) := by
        refine (hbase.trans (min_le_right _ _)).trans ?_
        rw [mul_assoc]
        refine mul_le_mul hpref_le (mul_le_mul hexp_le hf_le hf_nn (Real.exp_pos _).le)
          (mul_nonneg (Real.exp_pos _).le hf_nn) (by positivity)
      have heTailB' : Bmem (B.exp (B.neg (B.scalePow2 (B.mul alphaB.lowerBall (B.sq tB.lowerBall)) (-1))))
          (Real.exp (-(alphaB.lbOf * tB.lbOf ^ 2) / 2)) := by
        have h : -(alphaB.lbOf * tB.lbOf ^ 2 / 2) = -(alphaB.lbOf * tB.lbOf ^ 2) / 2 := (neg_div _ _).symm
        exact h ▸ heTailB
      have hbm := ((Bin_iff_Icc _ _).mp
        (Bmem_mul hprefB (Bmem_mul heTailB' (Bmem_ubOf fMinB)) hok)).2
      exact hreal.trans hbm
    exact BUb_bestUb hb1 hb2

/-- On `[0, ∞)`, `1 - x² / 6 ≤ sincReal x ≤ 1`. -/
private lemma sincReal_ge_one_sub_sq_div_six (x : ℝ) :
    1 - x ^ 2 / 6 ≤ sincReal x := by
  unfold sincReal
  split_ifs with hx
  · simp [hx]
  · suffices h : ∀ y : ℝ, 0 ≤ y → y - y ^ 3 / 6 ≤ Real.sin y by
      rcases lt_or_gt_of_ne hx with hneg | hpos
      · have hy := h (-x) (by linarith)
        rw [Real.sin_neg] at hy
        rw [le_div_iff_of_neg hneg]
        nlinarith
      · have hy := h x hpos.le
        rw [le_div_iff₀ hpos]
        nlinarith
    intro y hy
    have h1 : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
      intro t ht
      have hm : MonotoneOn (fun z : ℝ => Real.cos z - (1 - z ^ 2 / 2)) (Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (by fun_prop : Continuous _).continuousOn
        · exact (by fun_prop : Differentiable ℝ _).differentiableOn
        · intro z hz
          have hz_nn : 0 ≤ z := (interior_subset hz)
          have hd : HasDerivAt (fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2)) (z - Real.sin z) z := by
            have hcos := Real.hasDerivAt_cos z
            have hsq := (hasDerivAt_pow 2 z).div_const (2 : ℝ)
            exact (hcos.sub ((hasDerivAt_const z (1 : ℝ)).sub hsq)).congr_deriv (by ring)
          rw [hd.deriv]
          exact sub_nonneg.mpr (Real.sin_le hz_nn)
      have h0 := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
      dsimp only at h0
      simp only [Real.cos_zero, show (0 : ℝ) ^ 2 / 2 = 0 by ring, sub_zero, sub_self] at h0
      linarith
    have hm2 : MonotoneOn (fun z : ℝ => Real.sin z - (z - z ^ 3 / 6)) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (by fun_prop : Continuous _).continuousOn
      · exact (by fun_prop : Differentiable ℝ _).differentiableOn
      · intro z hz
        have hz_nn : 0 ≤ z := interior_subset hz
        have hd : HasDerivAt (fun u : ℝ => Real.sin u - (u - u ^ 3 / 6))
            (Real.cos z - (1 - z ^ 2 / 2)) z := by
          have hs := Real.hasDerivAt_sin z
          have hc := (hasDerivAt_pow 3 z).div_const (6 : ℝ)
          exact (hs.sub ((hasDerivAt_id z).sub hc)).congr_deriv (by ring)
        rw [hd.deriv]
        exact sub_nonneg.mpr (h1 z hz_nn)
    have h0 := hm2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
    dsimp only at h0
    simp only [Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_self] at h0
    linarith

/-- Inductively verifies `iBodyAbLoop` upper-bounds the body integral on `Ioc (k * step) ((k + rem) * step)`. -/
private lemma BUb_mul_const_left {cB xB : B} {c x : ℝ} (hc : Bmem cB c) (hc0 : 0 ≤ c)
    (hx : BUb xB x) : BUb (B.mul cB xB) (c * x) := by
  intro hok
  obtain ⟨_, hxo⟩ := B_mul_ok_parts hok
  exact (mul_le_mul_of_nonneg_left (hx hxo) hc0).trans
    ((Bin_iff_Icc _ _).mp (Bmem_mul hc (Bmem_ubOf xB) hok)).2

private lemma B_upperBall_ok_mp {x : B} (h : x.upperBall.ok = true) : x.ok = true := by
  rw [(B.upperBall_spec x).1] at h; exact h

private lemma iBodyAbStep_sound {tLoB tHiB kt4B polyB expHiB acc : B}
    {mu h sig2 d tLoR tHiR accR : ℝ}
    (ht_le : tLoR ≤ tHiR) (htLo_nn : 0 ≤ tLoR) (hsig2_pos : 0 < sig2)
    (hkt : ∀ t ∈ Ioc tLoR tHiR, Bmem kt4B (t ^ 2 * (Real.cos (mu * t) * sincReal (h * t))))
    (hpolyB : Bmem polyB (1 / 12 + d ^ 2 * tHiR ^ 2 / 45 + (43 / 10000 : ℝ) * d ^ 4 * tHiR ^ 4))
    (hexpB : Bmem expHiB (Real.exp (-(sig2 * tLoR ^ 2) / 2)))
    (hdtB : Bmem (B.sub tHiB tLoB) (tHiR - tLoR))
    (hf_int_panel : IntegrableOn (fun t : ℝ =>
      max (Real.cos (mu * t) * sincReal (h * t)) 0 * Real.exp (-(sig2 * t ^ 2) / 2) *
        (t ^ 2 / 12 + d ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * d ^ 4 * t ^ 6)) (Ioc tLoR tHiR) volume)
    (hacc : BUb acc accR) :
    BUb (bsel (B.nonpos kt4B) (bsel acc.ok acc badB)
        (B.add acc (B.mul (B.mul (B.mul (posPartB kt4B).upperBall polyB) expHiB) (B.sub tHiB tLoB))).upperBall)
      (accR + ∫ t in Ioc tLoR tHiR,
        max (Real.cos (mu * t) * sincReal (h * t)) 0 * Real.exp (-(sig2 * t ^ 2) / 2) *
          (t ^ 2 / 12 + d ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * d ^ 4 * t ^ 6)) := by
  let f : ℝ → ℝ := fun t =>
    max (Real.cos (mu * t) * sincReal (h * t)) 0 * Real.exp (-(sig2 * t ^ 2) / 2) *
      (t ^ 2 / 12 + d ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * d ^ 4 * t ^ 6)
  refine BUb_bsel (fun hnp => ?_) (fun _ => ?_)
  · have hzero : ∫ t in Ioc tLoR tHiR, f t = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      have ht_pos : 0 < t := lt_of_le_of_lt htLo_nn ht.1
      have hle0 : t ^ 2 * (Real.cos (mu * t) * sincReal (h * t)) ≤ 0 :=
        B.nonpos_sound hnp (hkt t ht)
      have hcs_le0 : Real.cos (mu * t) * sincReal (h * t) ≤ 0 :=
        nonpos_of_mul_nonpos_right hle0 (sq_pos_of_pos ht_pos)
      simp [f, max_eq_right hcs_le0]
    rw [hzero, add_zero]
    exact BUb_bsel (fun _ => hacc) (fun _ => BUb_badB _)
  · refine BUb_upperBall (BUb_add hacc (fun hok => ?_))
    obtain ⟨hleft_ok, _⟩ := B_mul_ok_parts hok
    obtain ⟨hkp_ok, _⟩ := B_mul_ok_parts hleft_ok
    obtain ⟨hkt_ok, _⟩ := B_mul_ok_parts hkp_ok
    have hkt_ok' : (posPartB kt4B).ok = true := B_upperBall_ok_mp hkt_ok
    have hkt_ub_nn : 0 ≤ (posPartB kt4B).upperBall.ubOf := by
      rw [(B.upperBall_spec (posPartB kt4B)).2.2]
      exact posPartB_ubOf_nonneg kt4B hkt_ok'
    have hconst : IntegrableOn (fun _ : ℝ =>
        (posPartB kt4B).upperBall.ubOf *
          (1 / 12 + d ^ 2 * tHiR ^ 2 / 45 + (43 / 10000 : ℝ) * d ^ 4 * tHiR ^ 4) *
          Real.exp (-(sig2 * tLoR ^ 2) / 2)) (Ioc tLoR tHiR) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hf_pt_le : ∀ t ∈ Ioc tLoR tHiR,
        f t ≤ (posPartB kt4B).upperBall.ubOf *
          (1 / 12 + d ^ 2 * tHiR ^ 2 / 45 + (43 / 10000 : ℝ) * d ^ 4 * tHiR ^ 4) *
          Real.exp (-(sig2 * tLoR ^ 2) / 2) := by
      intro t ht
      have ht_nn : 0 ≤ t := htLo_nn.trans ht.1.le
      have hkt_le : max (t ^ 2 * (Real.cos (mu * t) * sincReal (h * t))) 0 ≤
          (posPartB kt4B).upperBall.ubOf := by
        rw [(B.upperBall_spec (posPartB kt4B)).2.2]
        exact ((Bin_iff_Icc _ _).mp (Bmem_posPartB (hkt t ht) hkt_ok')).2
      have hkt_eq : t ^ 2 * max (Real.cos (mu * t) * sincReal (h * t)) 0 =
          max (t ^ 2 * (Real.cos (mu * t) * sincReal (h * t))) 0 := by
        rw [mul_max_of_nonneg _ _ (sq_nonneg t), mul_zero]
      have htsq : t ^ 2 ≤ tHiR ^ 2 := pow_le_pow_left₀ ht_nn ht.2 2
      have ht4 : t ^ 4 ≤ tHiR ^ 4 := pow_le_pow_left₀ ht_nn ht.2 4
      have hexp : Real.exp (-(sig2 * t ^ 2) / 2) ≤ Real.exp (-(sig2 * tLoR ^ 2) / 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : tLoR ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ htLo_nn ht.1.le 2
        have hm : sig2 * tLoR ^ 2 ≤ sig2 * t ^ 2 := mul_le_mul_of_nonneg_left hsq hsig2_pos.le
        exact div_le_div_of_nonneg_right (neg_le_neg hm) (by norm_num)
      have hpoly_le : 1 / 12 + d ^ 2 * t ^ 2 / 45 + (43 / 10000 : ℝ) * d ^ 4 * t ^ 4 ≤
          1 / 12 + d ^ 2 * tHiR ^ 2 / 45 + (43 / 10000 : ℝ) * d ^ 4 * tHiR ^ 4 := by
        have h1 : d ^ 2 * t ^ 2 / 45 ≤ d ^ 2 * tHiR ^ 2 / 45 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htsq (sq_nonneg d)) (by norm_num)
        have h2 : (43 / 10000 : ℝ) * d ^ 4 * t ^ 4 ≤ (43 / 10000 : ℝ) * d ^ 4 * tHiR ^ 4 :=
          mul_le_mul_of_nonneg_left ht4 (mul_nonneg (by norm_num) (by positivity))
        exact add_le_add (add_le_add_right h1 _) h2
      calc f t
          = max (t ^ 2 * (Real.cos (mu * t) * sincReal (h * t))) 0 *
              (1 / 12 + d ^ 2 * t ^ 2 / 45 + (43 / 10000 : ℝ) * d ^ 4 * t ^ 4) *
              Real.exp (-(sig2 * t ^ 2) / 2) := by dsimp only [f]; rw [← hkt_eq]; ring
        _ ≤ (posPartB kt4B).upperBall.ubOf *
              (1 / 12 + d ^ 2 * tHiR ^ 2 / 45 + (43 / 10000 : ℝ) * d ^ 4 * tHiR ^ 4) *
              Real.exp (-(sig2 * tLoR ^ 2) / 2) :=
            mul_le_mul (mul_le_mul hkt_le hpoly_le (by positivity) hkt_ub_nn) hexp
              (Real.exp_pos _).le (by positivity)
    have hint_le : ∫ t in Ioc tLoR tHiR, f t ≤
        (posPartB kt4B).upperBall.ubOf *
          (1 / 12 + d ^ 2 * tHiR ^ 2 / 45 + (43 / 10000 : ℝ) * d ^ 4 * tHiR ^ 4) *
          Real.exp (-(sig2 * tLoR ^ 2) / 2) * (tHiR - tLoR) := by
      have h1 := setIntegral_mono_on hf_int_panel hconst measurableSet_Ioc hf_pt_le
      rw [setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ht_le), mul_comm (tHiR - tLoR)] at h1
      exact h1
    exact hint_le.trans ((Bin_iff_Icc _ _).mp
      (Bmem_mul (Bmem_mul (Bmem_mul (Bmem_ubOf (posPartB kt4B).upperBall) hpolyB) hexpB) hdtB hok)).2

private lemma BUb_iBodyAbLoop {step mu h sig2 d : ℝ}
    (hstep_pos : 0 < step) (hh_pos : 0 < h) (hsig2_pos : 0 < sig2)
    {stepB muB hB sig2B d2B d4B : B}
    (hstepB : Bmem stepB step) (hmuB : Bmem muB mu) (hhB : Bmem hB h)
    (hsig2B : Bmem sig2B sig2) (hd2B : Bmem d2B (d ^ 2)) (hd4B : Bmem d4B (d ^ 4))
    (rem : ℕ) : ∀ (k : ℕ) {acc : B} {accR : ℝ}, BUb acc accR →
      BUb (iBodyAbLoop stepB muB hB sig2B d2B d4B k rem acc)
        (accR + ∫ t in Ioc ((↑k : ℝ) * step) ((↑(k + rem) : ℝ) * step),
          max (Real.cos (mu * t) * sincReal (h * t)) 0 * Real.exp (-(sig2 * t ^ 2) / 2) *
            (t ^ 2 / 12 + d ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * d ^ 4 * t ^ 6)) := by
  induction rem with
  | zero =>
    intro k acc accR hacc
    unfold iBodyAbLoop
    simp only [add_zero, Ioc_self, setIntegral_empty, add_zero]
    exact hacc
  | succ r ih =>
    intro k acc accR hacc
    unfold iBodyAbLoop
    set tLoR := (↑k : ℝ) * step
    set tHiR := (↑(k + 1) : ℝ) * step
    have ht_le : tLoR ≤ tHiR := by
      dsimp only [tLoR, tHiR]; push_cast; nlinarith
    have htLo_nn : 0 ≤ tLoR := mul_nonneg (Nat.cast_nonneg k) hstep_pos.le
    set tLoB := B.mul stepB (B.ofInt (Int.ofNat k))
    set tHiB := B.mul stepB (B.ofInt (Int.ofNat (k + 1)))
    set tIvB := B.hull tLoB tHiB
    have htLoB : Bmem tLoB tLoR := by
      have hm := Bmem_mul hstepB (Bmem_ofNat' k)
      rwa [mul_comm step (k : ℝ)] at hm
    have htHiB : Bmem tHiB tHiR := by
      have hm := Bmem_mul hstepB (Bmem_ofNat' (k + 1))
      rwa [mul_comm step ((k + 1 : ℕ) : ℝ)] at hm
    have htIv_mem : ∀ t ∈ Icc tLoR tHiR, Bmem tIvB t :=
      fun t ht => Bmem_hull_mem htLoB htHiB ht.1 ht.2
    -- Enclosure of `sincReal (h * t)` on `Icc tLoR tHiR`:
    let sincIvB := bsel (Nat.beq k 0)
      (B.hull (B.max (B.sub B.one (B.div (B.sq (B.mul hB tHiB)) B.six)) B.negOne) B.one)
      (B.div (B.sin (B.mul hB tIvB)) (B.mul hB tIvB))
    have hsinc_mem : ∀ t ∈ Ioc tLoR tHiR, Bmem sincIvB (sincReal (h * t)) := by
      intro t ht
      refine Bmem_bsel (fun hk0 => ?_) (fun hknz => ?_)
      · have hlo1 : max (1 - (h * tHiR) ^ 2 / 6) (-1) ≤ sincReal (h * t) := by
          refine max_le ?_ (abs_le.mp (abs_sincReal_le_one (h * t))).1
          have hht_le : h * t ≤ h * tHiR := mul_le_mul_of_nonneg_left ht.2 hh_pos.le
          have hht_nn : 0 ≤ h * t := mul_nonneg hh_pos.le (htLo_nn.trans ht.1.le)
          have hsq : (h * t) ^ 2 ≤ (h * tHiR) ^ 2 := pow_le_pow_left₀ hht_nn hht_le 2
          linarith [sincReal_ge_one_sub_sq_div_six (h * t)]
        have hhi1 : sincReal (h * t) ≤ 1 := (abs_le.mp (abs_sincReal_le_one (h * t))).2
        have hsLoB : Bmem (B.max (B.sub B.one (B.div (B.sq (B.mul hB tHiB)) B.six)) B.negOne)
            (max (1 - (h * tHiR) ^ 2 / 6) (-1)) :=
          Bmem_max (Bmem_sub Bmem_one (Bmem_div (Bmem_sq (Bmem_mul hhB htHiB)) Bmem_six)) Bmem_negOne
        exact Bmem_hull_mem hsLoB Bmem_one hlo1 hhi1
      · have ht_pos : 0 < t := lt_of_le_of_lt htLo_nn ht.1
        have hht_ne : h * t ≠ 0 := (mul_pos hh_pos ht_pos).ne'
        unfold sincReal
        rw [if_neg hht_ne]
        have hhtB := Bmem_mul hhB (htIv_mem t ⟨ht.1.le, ht.2⟩)
        exact Bmem_div (Bmem_sin hhtB) hhtB
    set kt4B := B.mul (B.sq tIvB) (B.mul (B.cos (B.mul muB tIvB)) sincIvB)
    set polyB := B.add inv12B
      (B.add (B.mul (B.mul d2B (B.sq tHiB)) inv45B)
             (B.mul (B.mul c4BodyB d4B) (B.sq (B.sq tHiB))))
    set expHiB := B.exp (B.neg (B.scalePow2 (B.mul sig2B (B.sq tLoB)) (-1)))
    set termB := B.mul (B.mul (B.mul (posPartB kt4B).upperBall polyB) expHiB) (B.sub tHiB tLoB)
    let f : ℝ → ℝ := fun t =>
      max (Real.cos (mu * t) * sincReal (h * t)) 0 * Real.exp (-(sig2 * t ^ 2) / 2) *
        (t ^ 2 / 12 + d ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * d ^ 4 * t ^ 6)
    have hf_cont : Continuous f := by
      have hsinc_cont : Continuous (fun t : ℝ => sincReal (h * t)) :=
        continuous_sincReal.comp (continuous_const.mul continuous_id)
      fun_prop
    have hf_int_panel : IntegrableOn f (Ioc tLoR tHiR) volume :=
      hf_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hf_int_tail : IntegrableOn f (Ioc tHiR ((↑(k + 1 + r) : ℝ) * step)) volume :=
      hf_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hsplit : ∫ t in Ioc tLoR ((↑(k + (r + 1)) : ℝ) * step), f t =
        (∫ t in Ioc tLoR tHiR, f t) +
          ∫ t in Ioc tHiR ((↑(k + 1 + r) : ℝ) * step), f t := by
      have heq : (↑(k + (r + 1)) : ℝ) * step = (↑(k + 1 + r) : ℝ) * step := by
        rw [show k + (r + 1) = k + 1 + r by omega]
      rw [heq]
      have hle2 : tHiR ≤ (↑(k + 1 + r) : ℝ) * step := by
        dsimp only [tHiR]; refine mul_le_mul_of_nonneg_right ?_ hstep_pos.le
        exact_mod_cast (by omega : k + 1 ≤ k + 1 + r)
      rw [← Ioc_union_Ioc_eq_Ioc ht_le hle2]
      exact setIntegral_union (by rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, h2.1]) measurableSet_Ioc hf_int_panel hf_int_tail
    have hkt_all : ∀ t ∈ Ioc tLoR tHiR, Bmem kt4B (t ^ 2 * (Real.cos (mu * t) * sincReal (h * t))) :=
      fun t ht => Bmem_mul (Bmem_sq (htIv_mem t ⟨ht.1.le, ht.2⟩))
        (Bmem_mul (Bmem_cos (Bmem_mul hmuB (htIv_mem t ⟨ht.1.le, ht.2⟩))) (hsinc_mem t ht))
    have hpolyB : Bmem polyB (1 / 12 + d ^ 2 * tHiR ^ 2 / 45 + (43 / 10000 : ℝ) * d ^ 4 * tHiR ^ 4) := by
      have hp := Bmem_add Bmem_inv12B
        (Bmem_add (Bmem_mul (Bmem_mul hd2B (Bmem_sq htHiB)) Bmem_inv45B)
          (Bmem_mul (Bmem_mul Bmem_c4BodyB hd4B) (Bmem_sq (Bmem_sq htHiB))))
      have heq : 1 / 12 + (d ^ 2 * tHiR ^ 2 * (1 / 45) + 43 / 10000 * d ^ 4 * (tHiR ^ 2) ^ 2) =
          1 / 12 + d ^ 2 * tHiR ^ 2 / 45 + (43 / 10000 : ℝ) * d ^ 4 * tHiR ^ 4 := by ring
      rwa [heq] at hp
    have hexpB : Bmem expHiB (Real.exp (-(sig2 * tLoR ^ 2) / 2)) := by
      have he := Bmem_exp (Bmem_neg (Bmem_half (Bmem_mul hsig2B (Bmem_sq htLoB))))
      have heq : -(sig2 * tLoR ^ 2 / 2) = -(sig2 * tLoR ^ 2) / 2 := (neg_div _ _).symm
      exact (congrArg (fun x => Bmem expHiB (Real.exp x)) heq).mp he
    have hpanel := iBodyAbStep_sound ht_le htLo_nn hsig2_pos hkt_all hpolyB hexpB
      (Bmem_sub htHiB htLoB) hf_int_panel hacc
    have hrec := ih (k + 1) hpanel
    have hsum_eq : accR + ∫ t in Ioc ((↑k : ℝ) * step) ((↑(k + (r + 1)) : ℝ) * step), f t =
        (accR + ∫ t in Ioc tLoR tHiR, f t) +
          ∫ t in Ioc ((↑(k + 1) : ℝ) * step) ((↑(k + 1 + r) : ℝ) * step), f t := by
      have he1 : (↑k : ℝ) * step = tLoR := rfl
      have he2 : tHiR = (↑(k + 1) : ℝ) * step := rfl
      rw [he1, hsplit, ← he2, ← add_assoc]
    exact BUb_mono (le_of_eq hsum_eq) hrec

/-- `BUb_iBodyAbUb`: exact upper bound on the `NEW_c` body integral at cutoff `δ := dB.ubOf`. -/
private lemma bsel_eq_t_newc {α : Type} {c : Bool} {a b : α} (h : c = true) : bsel c a b = a := by
  rw [h]; rfl

private lemma bsel_eq_f_newc {α : Type} {c : Bool} {a b : α} (h : c = false) : bsel c a b = b := by
  rw [h]; rfl

private lemma iBodyAbUb_eq_step (dB aB bB sB : B) (nPanels : ℕ)
    (hc : band (band (B.pos dB) (B.nonneg sB))
               (band (band (B.nonneg aB) (B.lt aB bB)) (Nat.blt 0 nPanels)) = true) :
    iBodyAbUb dB aB bB sB nPanels =
      (B.mul twoOverPiB
        (B.add
          (iBodyAbLoop
            (B.div (bsel (B.lt B.nine (B.div B.halfPiBall dB.upperBall))
                         B.nine (B.div B.halfPiBall dB.upperBall))
                   (B.ofInt (Int.ofNat nPanels)))
            (B.scalePow2 (B.add aB bB) (-1))
            (B.scalePow2 (B.sub bB aB) (-1))
            (B.add B.one (B.sq sB))
            (B.sq dB.upperBall) (B.sq (B.sq dB.upperBall)) 0 nPanels B.zero)
          (bsel (B.lt B.nine (B.div B.halfPiBall dB.upperBall))
            (B.mul cMaxBodyB
              (B.div (B.add
                (B.mul (B.sqrt (B.div B.piBall (B.scalePow2 (B.add B.one (B.sq sB)) 1)))
                       (B.erfc (B.mul (B.sqrt (B.scalePow2 (B.add B.one (B.sq sB)) (-1))) B.nine)))
                (B.mul B.nine (B.exp (B.neg (B.sq (B.mul (B.sqrt (B.scalePow2 (B.add B.one (B.sq sB)) (-1))) B.nine))))))
                (B.add B.one (B.sq sB))))
            B.zero))).upperBall := by
  unfold iBodyAbUb
  rw [bsel_eq_t_newc hc, B.withStrict_eq, B.withStrict_eq]

private lemma BUb_eq_of_eq {a b : B} {r : ℝ} (h : a = b) (hb : BUb b r) : BUb a r := by
  subst h; exact hb

private lemma iBodyAbUb_tail_bmem {sig2B : B} {sig2 : ℝ} (hsig2_pos : 0 < sig2)
    (hsig2B : Bmem sig2B sig2) :
    Bmem (B.mul cMaxBodyB
      (B.div (B.add (B.mul (B.sqrt (B.div B.piBall (B.scalePow2 sig2B 1)))
        (B.erfc (B.mul (B.sqrt (B.scalePow2 sig2B (-1))) B.nine)))
        (B.mul B.nine (B.exp (B.neg (B.sq (B.mul (B.sqrt (B.scalePow2 sig2B (-1))) B.nine)))))) sig2B))
      (cMaxBodyReal * ((Real.sqrt (Real.pi / (2 * sig2)) * erfcReal (Real.sqrt (sig2 / 2) * 9) +
        9 * Real.exp (-(sig2 * 9 ^ 2) / 2)) / sig2)) := by
  have hsHalfB := Bmem_sqrt (Bmem_half hsig2B)
  have hprefB := Bmem_sqrt (Bmem_div Bmem_piBall (Bmem_double hsig2B))
  have hzcB := Bmem_mul hsHalfB Bmem_nine
  have hezcB : Bmem (B.exp (B.neg (B.sq (B.mul (B.sqrt (B.scalePow2 sig2B (-1))) B.nine))))
      (Real.exp (-(sig2 * 9 ^ 2) / 2)) := by
    have h := Bmem_exp (Bmem_neg (Bmem_sq hzcB))
    have heq : -((Real.sqrt (sig2 / 2) * 9) ^ 2) = -(sig2 * 9 ^ 2) / 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ sig2 / 2)]; ring
    rwa [heq] at h
  exact Bmem_mul Bmem_cMaxBodyB (Bmem_div (Bmem_add (Bmem_mul hprefB (Bmem_erfc hzcB))
    (Bmem_mul Bmem_nine hezcB)) hsig2B)

theorem BUb_iBodyAbUb {dB aB bB sB : B} {a b s : ℝ} (_ha : 0 ≤ a) (hab : a < b) (_hs : 0 ≤ s)
    (haB : Bmem aB a) (hbB : Bmem bB b) (hsB : Bmem sB s) (nPanels : ℕ) :
    let δ := dB.ubOf
    BUb (iBodyAbUb dB aB bB sB nPanels)
      ((2 / Real.pi) * ∫ t in Ioc 0 (Real.pi / (2 * δ)),
        max (K_ab a b t) 0 * Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
          (t ^ 4 / 12 + δ ^ 2 * t ^ 6 / 45 + (43 / 10000 : ℝ) * δ ^ 4 * t ^ 8)) := by
  intro δ
  by_cases hc : band (band (B.pos dB) (B.nonneg sB))
      (band (band (B.nonneg aB) (B.lt aB bB)) (Nat.blt 0 nPanels)) = true
  · rw [iBodyAbUb_eq_step dB aB bB sB nPanels hc]
    obtain ⟨h1, h2⟩ := band_eq_true_iff.mp hc
    obtain ⟨hpd, _⟩ := band_eq_true_iff.mp h1
    obtain ⟨_, hnp⟩ := band_eq_true_iff.mp h2
    obtain ⟨_, hdLo_pos⟩ := B_pos_ok hpd
    have hδ_pos : 0 < δ := hdLo_pos.trans_le (B_lbOf_le_ubOf dB)
    have hnp_pos : 0 < nPanels := by simpa [Nat.blt_eq] using hnp
    set sig2 : ℝ := 1 + s ^ 2
    have hsig2_pos : 0 < sig2 := by positivity
    set mu : ℝ := (a + b) / 2
    set h : ℝ := (b - a) / 2
    have hh_pos : 0 < h := by dsimp only [h]; linarith
    set tFull : ℝ := Real.pi / (2 * δ)
    have htFull_pos : 0 < tFull := div_pos Real.pi_pos (by positivity)
    have hdHiB : Bmem dB.upperBall δ := Bmem_upperBall_ubOf dB
    have hsig2B : Bmem (B.add B.one (B.sq sB)) sig2 := Bmem_add Bmem_one (Bmem_sq hsB)
    have hmuB : Bmem (B.scalePow2 (B.add aB bB) (-1)) mu := Bmem_half (Bmem_add haB hbB)
    have hhB : Bmem (B.scalePow2 (B.sub bB aB) (-1)) h := Bmem_half (Bmem_sub hbB haB)
    have htFullB : Bmem (B.div B.halfPiBall dB.upperBall) tFull := by
      have hm := Bmem_div Bmem_halfPiBall hdHiB
      rwa [show Real.pi / 2 / δ = tFull by dsimp only [tFull]; ring] at hm
    have hd2B : Bmem (B.sq dB.upperBall) (δ ^ 2) := Bmem_sq hdHiB
    have hd4B : Bmem (B.sq (B.sq dB.upperBall)) (δ ^ 4) := by
      have hm := Bmem_sq hd2B; rwa [show (δ ^ 2) ^ 2 = δ ^ 4 by ring] at hm
    let g : ℝ → ℝ := fun t =>
      max (Real.cos (mu * t) * sincReal (h * t)) 0 * Real.exp (-(sig2 * t ^ 2) / 2) *
        (t ^ 2 / 12 + δ ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * δ ^ 4 * t ^ 6)
    have hg_eq : ∀ t ∈ Ioc 0 tFull,
        max (K_ab a b t) 0 * Real.exp (-(sig2 * t ^ 2) / 2) *
          (t ^ 4 / 12 + δ ^ 2 * t ^ 6 / 45 + (43 / 10000 : ℝ) * δ ^ 4 * t ^ 8) = g t := by
      intro t ht
      have ht_pos : 0 < t := ht.1
      have hK : K_ab a b t = Real.cos (mu * t) * sincReal (h * t) / t ^ 2 := by
        unfold K_ab; rfl
      rw [hK, show max (Real.cos (mu * t) * sincReal (h * t) / t ^ 2) 0 =
        max (Real.cos (mu * t) * sincReal (h * t)) 0 / t ^ 2 by
        rcases le_or_gt (Real.cos (mu * t) * sincReal (h * t)) 0 with hle | hgt
        · rw [max_eq_right hle, max_eq_right (div_nonpos_of_nonpos_of_nonneg hle (sq_nonneg t)), zero_div]
        · rw [max_eq_left hgt.le, max_eq_left (div_nonneg hgt.le (sq_nonneg t))]]
      dsimp only [g]
      field_simp [ht_pos.ne']
    have hcongr : ∫ t in Ioc 0 tFull,
        max (K_ab a b t) 0 * Real.exp (-(sig2 * t ^ 2) / 2) *
          (t ^ 4 / 12 + δ ^ 2 * t ^ 6 / 45 + (43 / 10000 : ℝ) * δ ^ 4 * t ^ 8) =
        ∫ t in Ioc 0 tFull, g t :=
      setIntegral_congr_fun measurableSet_Ioc hg_eq
    rw [hcongr]
    let dHi := dB.upperBall
    let sig2B := B.add B.one (B.sq sB)
    let tFullB := B.div B.halfPiBall dHi
    let useCap := B.lt B.nine tFullB
    let tailRaw :=
      let sHalf := B.sqrt (B.scalePow2 sig2B (-1))
      let pref := B.sqrt (B.div B.piBall (B.scalePow2 sig2B 1))
      let zc := B.mul sHalf B.nine
      let r1 := B.div (B.add (B.mul pref (B.erfc zc))
                             (B.mul B.nine (B.exp (B.neg (B.sq zc))))) sig2B
      B.mul cMaxBodyB r1
    let tNumB := bsel useCap B.nine tFullB
    let stepB := B.div tNumB (B.ofInt (Int.ofNat nPanels))
    let bodyB := iBodyAbLoop stepB (B.scalePow2 (B.add aB bB) (-1))
      (B.scalePow2 (B.sub bB aB) (-1)) sig2B (B.sq dHi) (B.sq (B.sq dHi)) 0 nPanels B.zero
    let tailB := bsel useCap tailRaw B.zero
    suffices hsuf : BUb (B.add bodyB tailB) (∫ t in Ioc 0 tFull, g t) from
      BUb_upperBall (BUb_mul_const_left Bmem_twoOverPiB (by positivity) hsuf)
    by_cases hcap : useCap = true
    · -- Capped at `tCap = 9 < tFull`: panels on `[0, 9]`, tail bounded via `cMaxBodyReal * ∫_9^∞ t² e^{-σ² t²/2} dt`
      have htNum_eq : tNumB = B.nine := bsel_eq_t_newc hcap
      have htail_eq : tailB = tailRaw := bsel_eq_t_newc hcap
      have h9_lt : (9 : ℝ) < tFull := B.lt_sound hcap Bmem_nine htFullB
      set step := (9 : ℝ) / nPanels
      have hstep_pos : 0 < step := div_pos (by norm_num) (Nat.cast_pos.mpr hnp_pos)
      have hstepB : Bmem stepB step := by
        show Bmem (B.div tNumB (B.ofInt (Int.ofNat nPanels))) step
        rw [htNum_eq]
        exact Bmem_div Bmem_nine (Bmem_ofNat' nPanels)
      have hloop := BUb_iBodyAbLoop hstep_pos hh_pos hsig2_pos hstepB hmuB hhB hsig2B hd2B hd4B
        nPanels 0 (BUb_of_Bmem Bmem_zero)
      have h0 : ((↑(0 : ℕ) : ℝ) * step) = 0 := by simp
      have hN : (↑(0 + nPanels) : ℝ) * step = (9 : ℝ) := by
        dsimp only [step]
        have hn : (nPanels : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnp_pos.ne'
        simp [mul_div_cancel₀ (9 : ℝ) hn]
      rw [h0, hN, zero_add] at hloop
      have hg_cont : Continuous g := by
        have hsinc_cont : Continuous (fun t : ℝ => sincReal (h * t)) :=
          continuous_sincReal.comp (continuous_const.mul continuous_id)
        fun_prop
      have hsplit : ∫ t in Ioc 0 tFull, g t =
          (∫ t in Ioc 0 9, g t) + ∫ t in Ioc 9 tFull, g t := by
        rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 9) h9_lt.le]
        exact setIntegral_union (by rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, h2.1]) measurableSet_Ioc
          (hg_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (hg_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      have htail_dom : IntegrableOn (fun t : ℝ => cMaxBodyReal * (t ^ 2 * Real.exp (-(sig2 * t ^ 2) / 2)))
          (Ioi (9 : ℝ)) volume :=
        (((integrable_pow_mul_exp_neg_mul_sq 2 (b := sig2 / 2) (by positivity)).congr
          (Eventually.of_forall fun t => by dsimp only; congr 2; ring)).const_mul cMaxBodyReal).integrableOn
      have htail_le : ∫ t in Ioc 9 tFull, g t ≤
          cMaxBodyReal * ((Real.sqrt (Real.pi / (2 * sig2)) * erfcReal (Real.sqrt (sig2 / 2) * 9) +
            9 * Real.exp (-(sig2 * 9 ^ 2) / 2)) / sig2) := by
        have hstep1 : ∫ t in Ioc 9 tFull, g t ≤
            ∫ t in Ioc 9 tFull, cMaxBodyReal * (t ^ 2 * Real.exp (-(sig2 * t ^ 2) / 2)) := by
          refine setIntegral_mono_on
            (hg_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            (htail_dom.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht => ?_
          have ht_pos : 0 < t := lt_trans (by norm_num) ht.1
          have hδt : δ * t ≤ Real.pi / 2 := by
            have := ht.2; dsimp only [tFull] at this
            rw [le_div_iff₀ (by positivity)] at this; linarith
          have hδt_sq : (δ * t) ^ 2 ≤ (Real.pi / 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hδt 2
          have hδt_4 : (δ * t) ^ 4 ≤ (Real.pi / 2) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hδt 4
          have hcs : max (Real.cos (mu * t) * sincReal (h * t)) 0 ≤ 1 := by
            refine max_le ?_ zero_le_one
            calc Real.cos (mu * t) * sincReal (h * t)
                ≤ |Real.cos (mu * t) * sincReal (h * t)| := le_abs_self _
              _ = |Real.cos (mu * t)| * |sincReal (h * t)| := abs_mul _ _
              _ ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _) (abs_sincReal_le_one _)
                  (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          have hpoly : 1 / 12 + δ ^ 2 * t ^ 2 / 45 + (43 / 10000 : ℝ) * δ ^ 4 * t ^ 4 ≤ cMaxBodyReal := by
            unfold cMaxBodyReal
            have : δ ^ 2 * t ^ 2 = (δ * t) ^ 2 := by ring
            have : δ ^ 4 * t ^ 4 = (δ * t) ^ 4 := by ring
            linarith
          calc g t
              = max (Real.cos (mu * t) * sincReal (h * t)) 0 *
                  (1 / 12 + δ ^ 2 * t ^ 2 / 45 + (43 / 10000 : ℝ) * δ ^ 4 * t ^ 4) *
                  (t ^ 2 * Real.exp (-(sig2 * t ^ 2) / 2)) := by dsimp only [g]; ring
            _ ≤ 1 * cMaxBodyReal * (t ^ 2 * Real.exp (-(sig2 * t ^ 2) / 2)) := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul hcs hpoly (by positivity) zero_le_one) (by positivity)
            _ = cMaxBodyReal * (t ^ 2 * Real.exp (-(sig2 * t ^ 2) / 2)) := by ring
        have hstep2 : ∫ t in Ioc 9 tFull, cMaxBodyReal * (t ^ 2 * Real.exp (-(sig2 * t ^ 2) / 2)) ≤
            ∫ t in Ioi (9 : ℝ), cMaxBodyReal * (t ^ 2 * Real.exp (-(sig2 * t ^ 2) / 2)) :=
          setIntegral_mono_set htail_dom
            (Eventually.of_forall fun t => mul_nonneg cMaxBodyReal_pos.le (by positivity))
            (Eventually.of_forall Ioc_subset_Ioi_self)
        have hval := integral_Ioi_sq_mul_exp_from hsig2_pos (by norm_num : (0 : ℝ) ≤ 9)
        refine (hstep1.trans hstep2).trans_eq ?_
        rw [integral_const_mul, hval]
      have htailB : BUb tailB (∫ t in Ioc 9 tFull, g t) := by
        exact BUb_eq_of_eq htail_eq
          (BUb_mono htail_le (BUb_of_Bmem (iBodyAbUb_tail_bmem hsig2_pos hsig2B)))
      rw [hsplit]
      exact BUb_add hloop htailB
    · -- No cap (`useCap = false`): uniform `nPanels` grid over `[0, tFull]`, `tail = 0`
      have hcapF : useCap = false := Bool.eq_false_iff.mpr hcap
      have htNum_eq : tNumB = tFullB := bsel_eq_f_newc hcapF
      have htail_eq : tailB = B.zero := bsel_eq_f_newc hcapF
      set step := tFull / nPanels
      have hstep_pos : 0 < step := div_pos htFull_pos (Nat.cast_pos.mpr hnp_pos)
      have hstepB : Bmem stepB step := by
        show Bmem (B.div tNumB (B.ofInt (Int.ofNat nPanels))) step
        rw [htNum_eq]
        exact Bmem_div htFullB (Bmem_ofNat' nPanels)
      have hloop := BUb_iBodyAbLoop hstep_pos hh_pos hsig2_pos hstepB hmuB hhB hsig2B hd2B hd4B
        nPanels 0 (BUb_of_Bmem Bmem_zero)
      have h0 : ((↑(0 : ℕ) : ℝ) * step) = 0 := by simp
      have hN : (↑(0 + nPanels) : ℝ) * step = tFull := by
        dsimp only [step]
        have hn : (nPanels : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnp_pos.ne'
        simp [mul_div_cancel₀ tFull hn]
      rw [h0, hN, zero_add] at hloop
      have htailB : BUb tailB 0 := BUb_eq_of_eq htail_eq (BUb_of_Bmem Bmem_zero)
      simpa only [add_zero] using BUb_add hloop htailB
  · have hcf : band (band (B.pos dB) (B.nonneg sB))
        (band (band (B.nonneg aB) (B.lt aB bB)) (Nat.blt 0 nPanels)) = false :=
      Bool.eq_false_iff.mpr hc
    have hbad : iBodyAbUb dB aB bB sB nPanels = badB := by
      unfold iBodyAbUb; exact bsel_eq_f_newc hcf
    rw [hbad]; exact BUb_badB _


end YuQ9.Cert.FourierSound


