-- Prove2me | Definitions.hex_75.hex_04.Def_XQ9H07
-- name    : XQ9H07
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T16:54:24.960041+00:00
-- url     : https://prove2.me/theorems/750466d0-a958-574f-92bc-c4a461dda2fb

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_0e.hex_ed.Def_YuHalf_C2002
import Definitions.hex_23.hex_fd.Def_YuHalf_C2009
import Definitions.hex_cf.hex_2e.Def_YuHalf_C2001
import Definitions.hex_61.hex_ed.Def_YuQ9_E700
import Definitions.hex_36.hex_a5.Def_YuQ9_E701
import Definitions.hex_d9.hex_84.Def_YuQ9_E702
import Definitions.hex_c2.hex_6d.Def_YuQ9_E794c
import Definitions.hex_ed.hex_c6.Def_YuQ9_E795
import Definitions.hex_58.hex_4f.Def_YuHalf_C2003
import Definitions.hex_9a.hex_20.Def_YuHalf_C2006
import Definitions.hex_b9.hex_95.Def_XQ9H00R
import Definitions.hex_95.hex_b3.Def_XQ9H03
import Definitions.hex_1b.hex_38.Def_XQ9H02
import Definitions.hex_b2.hex_5e.Def_XQ9H04
import Definitions.hex_b0.hex_da.Def_XQ9L_RatShim2
/-! upstream: YuQ9.Cert.FourierSoundS4 -/
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
/-
Copyright (c) 2026 YuQ9 Formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Soundness of `S4Lagrange` (Theorem 4.3, `w1d_tilt = 4`) primitives:
`g2ptB`, `m1AntiderivB`, `r1TailB`, `psiKValB`, `psiKDerivB`, `psiKLobeMinLb`,
`supLagrangePanelUb`, `s4BodyLoop`, `s4TailLoop`, `buildS4Model`,
`evalFcapUb`, `evalFtildeSlopeUb`.
-/

set_option autoImplicit false

namespace YuQ9.Cert.FourierSound

open scoped BigOperators Topology
open MeasureTheory Set Filter
open YuHalf.Cert YuQ9.Cert.FourierEval YuQ9.Fourier QStab

private lemma Bmem_hull_mem {a b : B} {x y z : ℝ} (ha : Bmem a x) (hb : Bmem b y)
    (h1 : x ≤ z) (h2 : z ≤ y) : Bmem (B.hull a b) z :=
  Bmem_hull ha hb ⟨(min_le_left x y).trans h1, h2.trans (le_max_right x y)⟩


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

private lemma M1_antideriv_diff {α ta tb : ℝ} (hα : 0 < α) (_hta : 0 ≤ ta) (hab : ta ≤ tb) :
    ∫ t in Ioc ta tb, t ^ 2 * Real.exp (-(α * t ^ 2) / 2) =
      M1_antideriv α tb - M1_antideriv α ta := by
  rw [← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_M1_antideriv hα t)
    (Continuous.intervalIntegrable (by fun_prop) ta tb)


private lemma BUb_mul_const_left {cB xB : B} {c x : ℝ} (hc : Bmem cB c) (hc0 : 0 ≤ c)
    (hx : BUb xB x) : BUb (B.mul cB xB) (c * x) := by
  intro hok
  obtain ⟨_, hxo⟩ := B_mul_ok_parts hok
  exact (mul_le_mul_of_nonneg_left (hx hxo) hc0).trans
    ((Bin_iff_Icc _ _).mp (Bmem_mul hc (Bmem_ubOf xB) hok)).2

private lemma B_upperBall_ok_mp {x : B} (h : x.upperBall.ok = true) : x.ok = true := by
  rw [(B.upperBall_spec x).1] at h; exact h

/-! ## 3. `S4Lagrange` Primitives (`Theorem 4.3`, `w1d_tilt = 4`) -/

private lemma Bmem_g1ptTermB {mB sigB : B} {m σ : ℝ} (hm : Bmem mB m) (hσ : Bmem sigB σ) :
    Bmem (g1ptTermB mB sigB) (σ * stdNormalPdf (m / σ) - m * PhiNegReal (m / σ)) := by
  unfold g1ptTermB stdNormalPdf
  have hz := Bmem_div hm hσ
  have hphi := Bmem_mul Bmem_invSqrt2PiB (Bmem_exp (Bmem_neg (Bmem_half (Bmem_sq hz))))
  have heq : 1 / Real.sqrt (2 * Real.pi) * Real.exp (-((m / σ) ^ 2 / 2)) =
      Real.exp (-((m / σ) ^ 2) / 2) / Real.sqrt (2 * Real.pi) := by
    rw [neg_div, one_div_mul_eq_div]
  rw [heq] at hphi
  exact Bmem_sub (Bmem_mul hσ hphi) (Bmem_mul hm (Bmem_PhiNeg hz))

theorem Bmem_g2ptB {muB deltaB tauB : B} {μ Δ τ : ℝ}
    (hμ : Bmem muB μ) (hΔ : Bmem deltaB Δ) (hτ : Bmem tauB τ) :
    Bmem (g2ptB muB deltaB tauB) (gaussExpect (Phi2pt μ Δ τ)) := by
  unfold g2ptB
  refine Bmem_bsel (fun hp => ?_) (fun _ => Bmem_badB _)
  have hτ_pos : 0 < τ := B.pos_sound hp hτ
  rw [gaussExpect_Phi2pt μ Δ hτ_pos, B.withStrict_eq]
  have hsigB := Bmem_sqrt (Bmem_add Bmem_one (Bmem_sq hτ))
  exact Bmem_add (Bmem_g1ptTermB (Bmem_sub hμ hΔ) hsigB)
    (Bmem_g1ptTermB (Bmem_add hμ hΔ) hsigB)

theorem Bmem_m1AntiderivB {alphaB tB : B} {α t : ℝ} (hα : Bmem alphaB α) (ht : Bmem tB t) :
    Bmem (m1AntiderivB alphaB tB) (M1_antideriv α t) := by
  unfold m1AntiderivB
  refine Bmem_bsel (fun hc => ?_) (fun _ => Bmem_badB _)
  obtain ⟨hpα, _⟩ := band_eq_true_iff.mp hc
  have hα_pos : 0 < α := B.pos_sound hpα hα
  rw [B.withStrict_eq, B.withStrict_eq, B.withStrict_eq]
  have hsa := Bmem_sqrt (Bmem_half hα)
  have hpref := Bmem_sqrt (Bmem_div Bmem_piBall (Bmem_double hα))
  have hz := Bmem_mul hsa ht
  have hexp : Bmem (B.exp (B.neg (B.sq (B.mul (B.sqrt (B.scalePow2 alphaB (-1))) tB))))
      (Real.exp (-(α * t ^ 2) / 2)) := by
    have h := Bmem_exp (Bmem_neg (Bmem_sq hz))
    have heq : -((Real.sqrt (α / 2) * t) ^ 2) = -(α * t ^ 2) / 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ α / 2)]; ring
    rwa [heq] at h
  unfold M1_antideriv
  have hdiv := Bmem_div (Bmem_sub (Bmem_mul hpref (Bmem_erf hz)) (Bmem_mul ht hexp)) hα
  rwa [show (Real.sqrt (Real.pi / (2 * α)) * erfReal (Real.sqrt (α / 2) * t) -
      t * Real.exp (-(α * t ^ 2) / 2)) / α =
      1 / α * (Real.sqrt (Real.pi / (2 * α)) * erfReal (Real.sqrt (α / 2) * t) -
        t * Real.exp (-(α * t ^ 2) / 2)) by ring] at hdiv

theorem Bmem_r1TailB {alphaB tB : B} {α t : ℝ} (hα : Bmem alphaB α) (ht : Bmem tB t) :
    Bmem (r1TailB alphaB tB) (∫ x in Ioi t, x ^ 2 * Real.exp (-(α * x ^ 2) / 2)) := by
  unfold r1TailB
  refine Bmem_bsel (fun hc => ?_) (fun _ => Bmem_badB _)
  obtain ⟨hpα, hnt⟩ := band_eq_true_iff.mp hc
  have hα_pos : 0 < α := B.pos_sound hpα hα
  have ht_nn : 0 ≤ t := B.nonneg_sound hnt ht
  rw [integral_Ioi_sq_mul_exp_from hα_pos ht_nn, B.withStrict_eq, B.withStrict_eq, B.withStrict_eq]
  have hsa := Bmem_sqrt (Bmem_half hα)
  have hpref := Bmem_sqrt (Bmem_div Bmem_piBall (Bmem_double hα))
  have hz := Bmem_mul hsa ht
  have hexp : Bmem (B.exp (B.neg (B.sq (B.mul (B.sqrt (B.scalePow2 alphaB (-1))) tB))))
      (Real.exp (-(α * t ^ 2) / 2)) := by
    have h := Bmem_exp (Bmem_neg (Bmem_sq hz))
    have heq : -((Real.sqrt (α / 2) * t) ^ 2) = -(α * t ^ 2) / 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ α / 2)]; ring
    rwa [heq] at h
  have hres := Bmem_div (Bmem_add (Bmem_mul ht hexp) (Bmem_mul hpref (Bmem_erfc hz))) hα
  rwa [add_comm (t * Real.exp (-(α * t ^ 2) / 2)) _] at hres

theorem Bmem_psiKValB {taB tbB lamB xB : B} {ta tb lam x : ℝ} {k : ℕ} (hx : x ≠ 0)
    (hta : Bmem taB ta) (htb : Bmem tbB tb) (hlam : Bmem lamB lam) (hxB : Bmem xB x) :
    Bmem (psiKValB taB tbB lamB k xB) (psi_k ta tb lam k x) := by
  unfold psiKValB psi_k
  set kPiB := B.mul (B.ofInt (Int.ofNat k)) B.piBall
  have hkPi : Bmem kPiB (↑k * Real.pi) := Bmem_mul (Bmem_ofNat' k) Bmem_piBall
  have hinvX := Bmem_inv hxB
  have hr : Bmem (B.sub (B.mul kPiB (B.inv xB)) B.one) (↑k * Real.pi / x - 1) := by
    have h := Bmem_sub (Bmem_mul hkPi hinvX) Bmem_one
    rwa [← div_eq_mul_inv] at h
  have hu4 : Bmem (B.add (B.sub (B.mul (B.sq kPiB) (B.inv xB)) (B.scalePow2 kPiB 1)) xB)
      ((↑k * Real.pi - x) ^ 2 / x) := by
    have h := Bmem_add (Bmem_sub (Bmem_mul (Bmem_sq hkPi) hinvX) (Bmem_double hkPi)) hxB
    rwa [show (↑k * Real.pi) ^ 2 * x⁻¹ - 2 * (↑k * Real.pi) + x = (↑k * Real.pi - x) ^ 2 / x by
      field_simp [hx]; ring] at h
  have hta2 := Bmem_sq hta
  have hcLam := Bmem_div hlam (Bmem_sq htb)
  have h1 := Bmem_mul (Bmem_half hta2) (Bmem_sq hr)
  have h2 := Bmem_mul (Bmem_mul hta2 Bmem_inv12B) (Bmem_sq hu4)
  have h3 := Bmem_mul hcLam (Bmem_sq hxB)
  have hres := Bmem_add (Bmem_add h1 h2) h3
  have heq : ta ^ 2 / 2 * (↑k * Real.pi / x - 1) ^ 2 +
      ta ^ 2 * (1 / 12) * ((↑k * Real.pi - x) ^ 2 / x) ^ 2 + lam / tb ^ 2 * x ^ 2 =
      ta ^ 2 / 2 * (↑k * Real.pi / x - 1) ^ 2 +
      ta ^ 2 / 12 * ((↑k * Real.pi - x) ^ 2 / x) ^ 2 + lam / tb ^ 2 * x ^ 2 := by ring
  rwa [heq] at hres

theorem Bmem_psiKDerivB {taB tbB lamB xB : B} {ta tb lam x : ℝ} {k : ℕ} (hx : x ≠ 0)
    (hta : Bmem taB ta) (htb : Bmem tbB tb) (hlam : Bmem lamB lam) (hxB : Bmem xB x) :
    Bmem (psiKDerivB taB tbB lamB k xB) (psi_k_deriv ta tb lam k x) := by
  unfold psiKDerivB psi_k_deriv
  have hkPi : Bmem (B.mul (B.ofInt (Int.ofNat k)) B.piBall) (↑k * Real.pi) :=
    Bmem_mul (Bmem_ofNat' k) Bmem_piBall
  have hkPi2 := Bmem_sq hkPi
  have hinvX := Bmem_inv hxB
  have hinvX2 := Bmem_sq hinvX
  have hr := Bmem_sub (Bmem_mul hkPi hinvX) Bmem_one
  have hu4 := Bmem_add (Bmem_sub (Bmem_mul hkPi2 hinvX) (Bmem_double hkPi)) hxB
  have hu4d1 := Bmem_sub Bmem_one (Bmem_mul hkPi2 hinvX2)
  have hta2 := Bmem_sq hta
  have hcLam := Bmem_div hlam (Bmem_sq htb)
  have h1 := Bmem_neg (Bmem_mul (Bmem_mul hta2 hr) (Bmem_mul hkPi hinvX2))
  have h2 := Bmem_mul (Bmem_div hta2 Bmem_six) (Bmem_mul hu4 hu4d1)
  have h3 := Bmem_double (Bmem_mul hcLam hxB)
  have hres := Bmem_add (Bmem_add h1 h2) h3
  have heq : -(ta ^ 2 * (↑k * Real.pi * x⁻¹ - 1) * (↑k * Real.pi * (x⁻¹) ^ 2)) +
      ta ^ 2 / 6 * (((↑k * Real.pi) ^ 2 * x⁻¹ - 2 * (↑k * Real.pi) + x) * (1 - (↑k * Real.pi) ^ 2 * (x⁻¹) ^ 2)) +
      2 * (lam / tb ^ 2 * x) =
      -(ta ^ 2) * (↑k * Real.pi / x - 1) * (↑k * Real.pi / x ^ 2) +
        ta ^ 2 / 6 * ((↑k * Real.pi) ^ 2 / x - 2 * (↑k * Real.pi) + x) *
          (1 - (↑k * Real.pi) ^ 2 / x ^ 2) +
        2 * (lam / tb ^ 2) * x := by
    field_simp [hx]
  rwa [heq] at hres

/-- Clean single-tangent lower bound on `ψ_k` for `x ∈ ((k - 1/2) π, min (k π) xMax]`. -/
private lemma BLb_psiKLobeMinLb_strict {taB tbB lamB xMaxB : B} {ta tb lam xMax x : ℝ}
    {k : ℕ} (hk : 1 ≤ k) (hta_pos : 0 < ta) (htb_pos : 0 < tb) (hlam_nn : 0 ≤ lam)
    (hta : Bmem taB ta) (htb : Bmem tbB tb) (hlam : Bmem lamB lam) (hxMax : Bmem xMaxB xMax)
    (hx_lo : ((k : ℝ) - 1 / 2) * Real.pi < x) (hx_hi : x ≤ min ((k : ℝ) * Real.pi) xMax)
    (x0Q : QPair) :
    BLb (psiKLobeMinLb taB tbB lamB k xMaxB x0Q) (psi_k ta tb lam k x) := by
  unfold psiKLobeMinLb
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set xaR := ↑k * Real.pi - Real.pi / 2
  set xbR := min (↑k * Real.pi) xMax
  have hxa_eq : xaR = ((k : ℝ) - 1 / 2) * Real.pi := by dsimp only [xaR]; ring
  have hxa_pos : 0 < xaR := by rw [hxa_eq]; nlinarith [Real.pi_pos, hk_ge]
  have hx_pos : 0 < x := hxa_pos.trans (hxa_eq ▸ hx_lo)
  set kPiB := B.mul (B.ofInt (Int.ofNat k)) B.piBall
  have hkPiB : Bmem kPiB (↑k * Real.pi) := Bmem_mul (Bmem_ofNat' k) Bmem_piBall
  have hxaB : Bmem (B.sub kPiB B.halfPiBall) xaR := Bmem_sub hkPiB Bmem_halfPiBall
  have hxbB : Bmem (B.min kPiB xMaxB) xbR := Bmem_min hkPiB hxMax
  refine BLb_bsel (fun hle => ?_) (fun _ => ?_)
  · exfalso
    have hxb_le_xa : xbR ≤ xaR := B.le_sound hle hxbB hxaB
    linarith [hxa_eq ▸ hx_lo]
  · refine BLb_bsel (fun hx0 => ?_) (fun _ => BLb_badB _)
    have hx0B : Bmem (qToB x0Q) (ratReal x0Q) := Bmem_qToB x0Q
    have hx0_pos : 0 < ratReal x0Q := B.pos_sound hx0 hx0B
    have htng := psi_k_tangent_le hta_pos htb_pos hlam_nn hk hx0_pos hx_pos
    have hlin : min (psi_k ta tb lam k (ratReal x0Q) + psi_k_deriv ta tb lam k (ratReal x0Q) * (xaR - ratReal x0Q))
        (psi_k ta tb lam k (ratReal x0Q) + psi_k_deriv ta tb lam k (ratReal x0Q) * (xbR - ratReal x0Q)) ≤
        psi_k ta tb lam k (ratReal x0Q) + psi_k_deriv ta tb lam k (ratReal x0Q) * (x - ratReal x0Q) := by
      have hlo : xaR ≤ x := (hxa_eq ▸ hx_lo).le
      rcases le_total 0 (psi_k_deriv ta tb lam k (ratReal x0Q)) with hd | hd
      · refine (min_le_left _ _).trans (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hlo _) hd) _)
      · refine (min_le_right _ _).trans (add_le_add_right (mul_le_mul_of_nonpos_left (sub_le_sub_right hx_hi _) hd) _)
    rw [B.withStrict_eq, B.withStrict_eq]
    have hv0B := Bmem_psiKValB (k := k) hx0_pos.ne' hta htb hlam hx0B
    have hd1B := Bmem_psiKDerivB (k := k) hx0_pos.ne' hta htb hlam hx0B
    have htAB := Bmem_add hv0B (Bmem_mul hd1B (Bmem_sub hxaB hx0B))
    have htBB := Bmem_add hv0B (Bmem_mul hd1B (Bmem_sub hxbB hx0B))
    exact BLb_mono (hlin.trans htng) (BLb_lowerBall (BLb_of_Bmem (Bmem_min htAB htBB)))

/-- Helper for `supLagrangeLobes`: every lobe `k + j` in `lobeX0s` is covered, AND `xMax ≤ (k + len - 1/2) π`. -/
private lemma supLagrangeLobes_spec {taB tbB lamB xMaxB : B} {ta tb lam xMax : ℝ}
    (hta_pos : 0 < ta) (htb_pos : 0 < tb) (hlam_nn : 0 ≤ lam)
    (hta : Bmem taB ta) (htb : Bmem tbB tb) (hlam : Bmem lamB lam) (hxMax : Bmem xMaxB xMax)
    (xs : List QPair) : ∀ (k : ℕ) (_hk : 1 ≤ k) (acc : B),
      let res := supLagrangeLobes taB tbB lamB xMaxB k acc xs
      res.ok = true →
      (acc.ok = true ∧ acc.ubOf ≤ res.ubOf) ∧
      xMax ≤ ((k + xs.length : ℕ) - (1 / 2 : ℝ)) * Real.pi ∧
      ∀ j ∈ Finset.Icc k (k + xs.length - 1),
        ∀ x : ℝ, ((j : ℝ) - 1 / 2) * Real.pi < x → x ≤ min ((j : ℝ) * Real.pi) xMax →
          -psi_k ta tb lam j x ≤ res.ubOf := by
  induction xs with
  | nil =>
    intro k hk acc res hok
    have hres_def : res = bsel (B.le xMaxB (B.sub (B.mul (B.ofInt (Int.ofNat k)) B.piBall) B.halfPiBall)) acc badB := rfl
    cases hc : B.le xMaxB (B.sub (B.mul (B.ofInt (Int.ofNat k)) B.piBall) B.halfPiBall)
    · have hbad : res = badB := by rw [hres_def, hc]; rfl
      rw [hbad] at hok; cases hok
    · have hres_eq : res = acc := by rw [hres_def, hc]; rfl
      rw [hres_eq] at hok ⊢
      have hkPiB : Bmem (B.mul (B.ofInt (Int.ofNat k)) B.piBall) (↑k * Real.pi) :=
        Bmem_mul (Bmem_ofNat' k) Bmem_piBall
      have hcut : xMax ≤ ↑k * Real.pi - Real.pi / 2 :=
        B.le_sound hc hxMax (Bmem_sub hkPiB Bmem_halfPiBall)
      refine ⟨⟨hok, le_rfl⟩, ?_, fun j hj => by simp at hj; omega⟩
      simp only [List.length_nil, add_zero]
      linarith
  | cons x0 rest ih =>
    intro k hk acc res hok
    have hrec := ih (k + 1) (by omega)
      (maxUb acc (B.neg (psiKLobeMinLb taB tbB lamB k xMaxB x0)).upperBall) hok
    have hmax_ok : (maxUb acc (B.neg (psiKLobeMinLb taB tbB lamB k xMaxB x0)).upperBall).ok = true :=
      hrec.1.1
    obtain ⟨hacc_ok, hcand_ok⟩ := maxUb_ok_parts' hmax_ok
    have hacc_le := (maxUb_ubOf_ge_left hmax_ok).trans hrec.1.2
    have hcand_le := (maxUb_ubOf_ge_right hmax_ok).trans hrec.1.2
    refine ⟨⟨hacc_ok, hacc_le⟩, ?_, ?_⟩
    · have := hrec.2.1
      rw [show k + (x0 :: rest).length = k + 1 + rest.length by simp; omega]
      exact this
    · intro j hj x hx_lo hx_hi
      rw [Finset.mem_Icc] at hj
      rcases eq_or_lt_of_le hj.1 with rfl | hgt
      · have hlb := BLb_psiKLobeMinLb_strict hk hta_pos htb_pos hlam_nn hta htb hlam hxMax
          hx_lo hx_hi x0
        have hcand_spec : -psi_k ta tb lam k x ≤
            (B.neg (psiKLobeMinLb taB tbB lamB k xMaxB x0)).upperBall.ubOf := by
          have hup := B.upperBall_spec (B.neg (psiKLobeMinLb taB tbB lamB k xMaxB x0))
          rw [hup.2.2]
          have hneg_ok : (B.neg (psiKLobeMinLb taB tbB lamB k xMaxB x0)).ok = true := by
            rw [← hup.1]; exact hcand_ok
          exact BUb_neg hlb hneg_ok
        exact hcand_spec.trans hcand_le
      · refine hrec.2.2 j (Finset.mem_Icc.mpr ⟨by omega, by simp at hj; omega⟩) x hx_lo hx_hi

/-- Soundness of `supLagrangePanelUb` (`Theorem 4.3, Part (2)`).
Note `xMax` uses `δ * tb` (`dHiB.ubOf * tb`), matching `sup_lagrange_panel_le` cleanly with `x ≠ (k - 1/2) π`. -/
theorem BUb_supLagrangePanelUb {taB tbB dHiB lamB : B} {ta tb δ lam : ℝ}
    (hta : Bmem taB ta) (htb : Bmem tbB tb) (hd : Bmem dHiB δ) (hlam : Bmem lamB lam)
    (lobeX0s : List QPair) {t w : ℝ} (ht : t ∈ Icc ta tb) (hw0 : 0 < w) (hwδ : w ≤ δ ^ 2)
    (hcos : Real.cos (Real.sqrt w * t) ≠ 0) :
    BUb (supLagrangePanelUb taB tbB dHiB lamB lobeX0s)
      (Real.log |Real.cos (Real.sqrt w * t)| / w - lam * w) := by
  unfold supLagrangePanelUb
  cases hc : band (band (B.pos taB) (B.le taB tbB)) (band (B.pos dHiB) (B.nonneg lamB)) <;>
    simp only [bsel]
  · exact BUb_badB _
  · obtain ⟨h1, h2⟩ := band_eq_true_iff.mp hc
    obtain ⟨hpta, hle⟩ := band_eq_true_iff.mp h1
    obtain ⟨hpd, hnnl⟩ := band_eq_true_iff.mp h2
    have hta_pos : 0 < ta := B.pos_sound hpta hta
    have htab : ta ≤ tb := B.le_sound hle hta htb
    have htb_pos : 0 < tb := hta_pos.trans_le htab
    have hδ_pos : 0 < δ := B.pos_sound hpd hd
    have hlam_nn : 0 ≤ lam := B.nonneg_sound hnnl hlam
    intro hok
    set xMaxB := (B.mul dHiB tbB).upperBall
    set h0B := (B.neg (B.scalePow2 (B.sq taB) (-1))).upperBall
    have hxMax_mem : Bmem xMaxB xMaxB.ubOf := Bmem_ubOf xMaxB
    have hspec := supLagrangeLobes_spec hta_pos htb_pos hlam_nn hta htb hlam hxMax_mem
      lobeX0s 1 le_rfl h0B hok
    have hxMax_ok : (B.mul dHiB tbB).ok = true :=
      B_mul_ok_of (B_pos_ok hpd).1 (B_le_ok hle).2
    have hdt_le_xMax : δ * tb ≤ xMaxB.ubOf := by
      rw [(B.upperBall_spec (B.mul dHiB tbB)).2.2]
      exact ((Bin_iff_Icc _ _).mp (Bmem_mul hd htb hxMax_ok)).2
    have hK_cut : δ * tb ≤ ((lobeX0s.length : ℝ) + 1 / 2) * Real.pi := by
      have h := hspec.2.1
      push_cast at h
      linarith
    have hh0 : -(ta ^ 2) / 2 ≤ (supLagrangeLobes taB tbB lamB xMaxB 1 h0B lobeX0s).ubOf := by
      have h0_le : -(ta ^ 2) / 2 ≤ h0B.ubOf := by
        rw [(B.upperBall_spec (B.neg (B.scalePow2 (B.sq taB) (-1)))).2.2]
        have he := Bmem_neg (Bmem_half (Bmem_sq hta))
        have he' : Bmem (B.neg (B.scalePow2 (B.sq taB) (-1))) (-(ta ^ 2) / 2) := by
          have : -(ta ^ 2 / 2) = -(ta ^ 2) / 2 := (neg_div _ _).symm
          exact this ▸ he
        exact ((Bin_iff_Icc _ _).mp (he' (B_upperBall_ok_mp hspec.1.1))).2
      exact h0_le.trans hspec.1.2
    -- Choose minimal `K' ≤ lobeX0s.length` with `δ * tb ≤ (K' + 1/2) π` so every `k ∈ [1, K']`
    -- has `((k : ℝ) - 1/2) π < δ * tb ≤ min(kπ, xMaxB.ubOf)`!
    have hexK : ∃ K' : ℕ, K' ≤ lobeX0s.length ∧ δ * tb ≤ ((K' : ℝ) + 1 / 2) * Real.pi ∧
        (∀ m : ℕ, m < K' → ((m : ℝ) + 1 / 2) * Real.pi < δ * tb) := by
      classical
      let P : ℕ → Prop := fun n => δ * tb ≤ ((n : ℝ) + 1 / 2) * Real.pi
      have hex : ∃ n, P n := ⟨lobeX0s.length, hK_cut⟩
      refine ⟨Nat.find hex, Nat.find_min' hex hK_cut, Nat.find_spec hex, fun m hm => ?_⟩
      exact lt_of_not_ge (Nat.find_min hex hm)
    obtain ⟨K', hK'_le, hK'_cut, hK'_min⟩ := hexK
    refine sup_lagrange_panel_le (K := K') hta_pos htab hδ_pos hlam_nn hK'_cut hh0
      (fun k hk x hx => ?_) ht hw0 hwδ hcos
    have hk_icc := Finset.mem_Icc.mp hk
    have hkl : ((k : ℝ) - 1 / 2) * Real.pi < δ * tb := by
      have hm := hK'_min (k - 1) (by omega)
      have hcast : ((k - 1 : ℕ) : ℝ) + 1 / 2 = (k : ℝ) - 1 / 2 := by
        rw [Nat.cast_sub hk_icc.1, Nat.cast_one]; ring
      rwa [hcast] at hm
    have hfull : ((k : ℝ) - 1 / 2) * Real.pi < min ((k : ℝ) * Real.pi) xMaxB.ubOf :=
      lt_min (by linarith [Real.pi_pos]) (hkl.trans_le hdt_le_xMax)
    rcases eq_or_lt_of_le hx.1 with heq | hlt
    · have hlim : Tendsto (fun ε : ℝ => -psi_k ta tb lam k (x + ε)) (𝓝[>] 0)
          (𝓝 (-psi_k ta tb lam k x)) := by
        have hxpos : 0 < x := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_icc.1
          rw [← heq]; exact mul_pos (by linarith) Real.pi_pos
        have hcont : ContinuousAt (fun y : ℝ => -psi_k ta tb lam k y) x :=
          (hasDerivAt_psi_k ta tb lam k hxpos.ne').continuousAt.neg
        have hadd : ContinuousAt (fun ε : ℝ => x + ε) 0 := continuousAt_const.add continuousAt_id
        have hcomp : ContinuousAt (fun ε : ℝ => -psi_k ta tb lam k (x + ε)) 0 :=
          (show ContinuousAt (fun y : ℝ => -psi_k ta tb lam k y) (x + 0) by
            rw [add_zero]; exact hcont).comp hadd
        have htend := hcomp.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa only [add_zero] using htend
      refine le_of_tendsto hlim ?_
      have hgap : 0 < min ((k : ℝ) * Real.pi) xMaxB.ubOf - x := by linarith
      filter_upwards [Ioo_mem_nhdsGT hgap] with ε hε
      refine hspec.2.2 k (Finset.mem_Icc.mpr ⟨hk_icc.1, by omega⟩) (x + ε)
        (by linarith [hε.1]) (by linarith [hε.2])
    · have hmin_le : min ((k : ℝ) * Real.pi) (δ * tb) ≤ min ((k : ℝ) * Real.pi) xMaxB.ubOf :=
        min_le_min_left _ hdt_le_xMax
      exact hspec.2.2 k (Finset.mem_Icc.mpr ⟨hk_icc.1, by omega⟩) x hlt (hx.2.trans hmin_le)

private lemma BUb_s4BodyLoop {dt mu delta alpha : ℝ} (hdt_pos : 0 < dt) (hα_pos : 0 < alpha)
    {dtB muB deltaB alphaB : B}
    (hdtB : Bmem dtB dt) (hmuB : Bmem muB mu) (hdeltaB : Bmem deltaB delta) (hαB : Bmem alphaB alpha)
    (rem : ℕ) : ∀ (k : ℕ) {prevM1 acc : B} {accR : ℝ},
      Bmem prevM1 (M1_antideriv alpha ((↑k : ℝ) * dt)) →
      BUb acc accR →
      ∃ κ_b : Fin rem → ℝ,
        (∀ i : Fin rem, 0 ≤ κ_b i) ∧
        (∀ i : Fin rem, ∀ t ∈ Ioc ((↑(k + i.1) : ℝ) * dt) ((↑(k + i.1 + 1) : ℝ) * dt),
          Real.cos (mu * t) * Real.cos (delta * t) ≤ κ_b i) ∧
        BUb (s4BodyLoop dtB muB deltaB alphaB k rem prevM1 acc)
          (accR + ∑ i : Fin rem, (1 / 12 : ℝ) * κ_b i *
            (M1_antideriv alpha ((↑(k + i.1 + 1) : ℝ) * dt) -
             M1_antideriv alpha ((↑(k + i.1) : ℝ) * dt))) := by
  induction rem with
  | zero =>
    intro k prevM1 acc accR _ hacc
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simpa [s4BodyLoop] using hacc⟩
  | succ r ih =>
    intro k prevM1 acc accR hprev hacc
    set taR := (↑k : ℝ) * dt
    set tbR := (↑(k + 1) : ℝ) * dt
    have htaB : Bmem (B.mul dtB (B.ofInt (Int.ofNat k))) taR := by
      have hm := Bmem_mul hdtB (Bmem_ofNat' k)
      rwa [mul_comm dt (k : ℝ)] at hm
    have htbB : Bmem (B.mul dtB (B.ofInt (Int.ofNat (k + 1)))) tbR := by
      have hm := Bmem_mul hdtB (Bmem_ofNat' (k + 1))
      rwa [mul_comm dt ((k + 1 : ℕ) : ℝ)] at hm
    set curM1B := m1AntiderivB alphaB (B.mul dtB (B.ofInt (Int.ofNat (k + 1))))
    have hcurM1 : Bmem curM1B (M1_antideriv alpha tbR) := Bmem_m1AntiderivB hαB htbB
    set tIvB := B.hull (B.mul dtB (B.ofInt (Int.ofNat k))) (B.mul dtB (B.ofInt (Int.ofNat (k + 1))))
    set kcB := B.mul (B.cos (B.mul muB tIvB)) (B.cos (B.mul deltaB tIvB))
    set kcPosB := posPartB kcB
    let κ0 : ℝ := if kcPosB.ok = true then kcPosB.ubOf else 1
    have hκ0_nn : 0 ≤ κ0 := by
      dsimp only [κ0]; split_ifs with h
      · exact posPartB_ubOf_nonneg kcB h
      · exact zero_le_one
    have hκ0_ub : ∀ t ∈ Ioc taR tbR, Real.cos (mu * t) * Real.cos (delta * t) ≤ κ0 := by
      intro t ht
      dsimp only [κ0]; split_ifs with h
      · have htB := Bmem_hull_mem htaB htbB ht.1.le ht.2
        have hcsB : Bmem kcB (Real.cos (mu * t) * Real.cos (delta * t)) :=
          Bmem_mul (Bmem_cos (Bmem_mul hmuB htB)) (Bmem_cos (Bmem_mul hdeltaB htB))
        exact (le_max_left _ _).trans ((Bin_iff_Icc _ _).mp (Bmem_posPartB hcsB h)).2
      · calc Real.cos (mu * t) * Real.cos (delta * t)
            ≤ |Real.cos (mu * t) * Real.cos (delta * t)| := le_abs_self _
          _ = |Real.cos (mu * t)| * |Real.cos (delta * t)| := abs_mul _ _
          _ ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
              (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    have hdm_nn : 0 ≤ M1_antideriv alpha tbR - M1_antideriv alpha taR := by
      have hm_eq := M1_antideriv_diff hα_pos (show 0 ≤ taR by positivity)
        (show taR ≤ tbR by dsimp only [taR, tbR]; push_cast; nlinarith)
      rw [← hm_eq]
      exact setIntegral_nonneg measurableSet_Ioc fun t _ =>
        mul_nonneg (sq_nonneg t) (Real.exp_pos _).le
    have htermB : BUb (B.mul (B.mul kcPosB (posPartB (B.sub curM1B prevM1))) inv12B)
        ((1 / 12 : ℝ) * κ0 * (M1_antideriv alpha tbR - M1_antideriv alpha taR)) := by
      intro hok
      obtain ⟨hleft_ok, _⟩ := B_mul_ok_parts hok
      obtain ⟨hkc_ok, hdm_ok⟩ := B_mul_ok_parts hleft_ok
      have hκ_eq : κ0 = kcPosB.ubOf := if_pos hkc_ok
      rw [hκ_eq]
      have hdmB : Bmem (posPartB (B.sub curM1B prevM1))
          (M1_antideriv alpha tbR - M1_antideriv alpha taR) := by
        have h := Bmem_posPartB (Bmem_sub hcurM1 hprev)
        rwa [max_eq_left hdm_nn] at h
      have hbm := ((Bin_iff_Icc _ _).mp (Bmem_mul (Bmem_mul (Bmem_ubOf kcPosB) hdmB) Bmem_inv12B hok)).2
      linarith [hbm]
    obtain ⟨κ_rest, hnn_r, hub_r, hbound_r⟩ := ih (k + 1) hcurM1
      (BUb_upperBall (BUb_add hacc htermB))
    refine ⟨Fin.cons κ0 κ_rest, ?_, ?_, ?_⟩
    · intro i; refine Fin.cases hκ0_nn hnn_r i
    · intro i t ht
      refine Fin.cases (fun h => hκ0_ub t h) (fun j h => ?_) i ht
      refine hub_r j t ?_
      have he1 : (↑(k + 1 + j.1) : ℝ) = (↑(k + (j.1 + 1)) : ℝ) := by norm_cast; omega
      have he2 : (↑(k + 1 + j.1 + 1) : ℝ) = (↑(k + (j.1 + 1) + 1) : ℝ) := by norm_cast; omega
      exact ⟨by rw [he1]; exact h.1, by rw [he2]; exact h.2⟩
    · refine BUb_mono (le_of_eq ?_) hbound_r
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, add_zero, Fin.val_succ]
      have hcon : (∑ j : Fin r, (1 / 12 : ℝ) * κ_rest j *
            (M1_antideriv alpha (↑(k + (j.1 + 1) + 1) * dt) - M1_antideriv alpha (↑(k + (j.1 + 1)) * dt))) =
          ∑ j : Fin r, (1 / 12 : ℝ) * κ_rest j *
            (M1_antideriv alpha (↑(k + 1 + j.1 + 1) * dt) - M1_antideriv alpha (↑(k + 1 + j.1) * dt)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have he1 : k + (j.1 + 1) = k + 1 + j.1 := by omega
        rw [he1]
      rw [hcon, ← add_assoc]

/-- Extract real data witnessing an `S4Model` built by `buildS4Model`. -/
structure S4RealModel (J : ℕ) where
  gHi : ℝ
  mBody : ℝ
  iExpTot : ℝ
  c : Fin J → ℝ
  lam : Fin J → ℝ
  H : Fin J → ℝ
  hc_nn : ∀ j, 0 ≤ c j
  hlam_nn : ∀ j, 0 ≤ lam j

private lemma list_getElem_congr {α : Type} {l1 l2 : List α} (hl : l1 = l2)
    {i j : ℕ} (hi : i = j) (h1 : i < l1.length) (h2 : j < l2.length) :
    l1[i]'h1 = l2[j]'h2 := by
  subst hl; subst hi; rfl

private lemma bsel_eq_left {α : Type} {c : Bool} {a b : α} (h : c = true) :
    bsel c a b = a := by rw [h]; rfl

private lemma bsel_eq_right {α : Type} {c : Bool} {a b : α} (h : c = false) :
    bsel c a b = b := by rw [h]; rfl

/-- Soundness of `s4TailLoop`: produces a valid witness matching `s4_lagrange_Fcap_bound` tail sum
AND links every ball in `terms` (`m.terms`) cleanly! -/
private lemma s4TailLoop_spec {mu delta tau δ : ℝ} (_hδ : 0 < δ) (hτ : 0 < tau)
    {muB deltaB tau2B dHiB : B}
    (hmuB : Bmem muB mu) (hdeltaB : Bmem deltaB delta)
    (htau2B : Bmem tau2B (tau ^ 2)) (hdHiB : Bmem dHiB δ)
    (panels : List S4TailPanel) :
    ∀ (taQ : QPair) (iAcc : B) (accTerms : List S4Term) (iAccR : ℝ),
      qPos taQ = true →
      BUb iAcc iAccR →
      let res := s4TailLoop muB deltaB tau2B dHiB taQ iAcc accTerms panels
      res.2.2.2 = true →
      ∃ (tCuts : Fin (panels.length + 1) → ℝ) (κ_abs κ_pos lamR HR : Fin panels.length → ℝ),
        tCuts 0 = ratReal taQ ∧
        tCuts (Fin.last panels.length) = ratReal res.2.1 ∧
        qPos res.2.1 = true ∧
        (∀ j : Fin panels.length, tCuts j.castSucc < tCuts j.succ) ∧
        (∀ j : Fin panels.length, 0 ≤ κ_abs j) ∧
        (∀ j : Fin panels.length, ∀ t ∈ Ioc (tCuts j.castSucc) (tCuts j.succ),
          |Real.cos (mu * t) * Real.cos (delta * t)| ≤ κ_abs j) ∧
        (∀ j : Fin panels.length, 0 ≤ κ_pos j) ∧
        (∀ j : Fin panels.length, ∀ t ∈ Ioc (tCuts j.castSucc) (tCuts j.succ),
          Real.cos (mu * t) * Real.cos (delta * t) ≤ κ_pos j) ∧
        (∀ j : Fin panels.length, 0 ≤ lamR j) ∧
        (∀ j : Fin panels.length, ∀ t ∈ Ioc (tCuts j.castSucc) (tCuts j.succ),
          ∀ w, 0 < w → w ≤ δ ^ 2 → Real.cos (Real.sqrt w * t) ≠ 0 →
            Real.log |Real.cos (Real.sqrt w * t)| / w - lamR j * w ≤ HR j) ∧
        BUb res.1 (iAccR + ∑ j : Fin panels.length,
          κ_pos j * (I_exp (tCuts j.castSucc) (tau ^ 2) - I_exp (tCuts j.succ) (tau ^ 2)) *
            Real.exp (-(tCuts j.castSucc ^ 2) / 2)) ∧
        res.2.2.1.length = panels.length + accTerms.length ∧
        (∃ hlen : res.2.2.1.length = panels.length + accTerms.length,
          (∀ j : Fin panels.length,
            let tm := res.2.2.1[panels.length - 1 - j.1]'(by omega)
            tm.c.ok = true ∧
            κ_abs j * (I_exp (tCuts j.castSucc) (tau ^ 2) - I_exp (tCuts j.succ) (tau ^ 2)) ≤ tm.c.ubOf ∧
            Bmem tm.lam (lamR j) ∧
            tm.H.ok = true ∧ HR j ≤ tm.H.ubOf) ∧
          (∀ m : Fin accTerms.length,
            res.2.2.1[panels.length + m.1]'(by omega) = accTerms[m.1])) := by
  induction panels with
  | nil =>
    intro taQ iAcc accTerms iAccR hpos hacc res hok
    have hlen : res.2.2.1.length = ([] : List S4Term).length + accTerms.length := by
      simp [res, s4TailLoop]
    refine ⟨fun _ => ratReal taQ, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
      rfl, rfl, hpos, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      by simpa [res, s4TailLoop] using hacc, hlen,
      ⟨hlen, fun j => j.elim0, fun m => by simp [res, s4TailLoop]⟩⟩
  | cons p rest ih =>
    intro taQ iAcc accTerms iAccR hpos hacc res hok
    set taB := qToB taQ
    set tbB := qToB p.tHi
    set lamB := qToB p.lam
    cases hstep : band (band (qPos taQ) (qLt taQ p.tHi)) (qNonneg p.lam)
    · have hfl : (s4TailLoop muB deltaB tau2B dHiB taQ iAcc accTerms (p :: rest)).2.2.2 = false := by
        change (bsel (band (band (qPos taQ) (qLt taQ p.tHi)) (qNonneg p.lam)) _
          (badB, taQ, [], false)).2.2.2 = false
        rw [bsel_eq_right hstep]
      have hok' : (s4TailLoop muB deltaB tau2B dHiB taQ iAcc accTerms (p :: rest)).2.2.2 = true := hok
      rw [hfl] at hok'; exact absurd hok' Bool.false_ne_true
    · obtain ⟨h1, hlam_nn_b⟩ := band_eq_true_iff.mp hstep
      obtain ⟨hta_pos_b, hlt_b⟩ := band_eq_true_iff.mp h1
      have hta_pos : 0 < ratReal taQ := (qPos_sound hta_pos_b).2
      have hta_lt_tb : ratReal taQ < ratReal p.tHi := (qLt_sound hlt_b).2.2
      have htb_pos_b : qPos p.tHi = true := qPos_of_gt hta_pos_b hlt_b
      have hlam_nn : 0 ≤ ratReal p.lam := (qNonneg_sound hlam_nn_b).2
      have htaB : Bmem taB (ratReal taQ) := Bmem_qToB taQ
      have htbB : Bmem tbB (ratReal p.tHi) := Bmem_qToB p.tHi
      have hlamB : Bmem lamB (ratReal p.lam) := Bmem_qToB p.lam
      set wjB := iExpDiffUb taB tbB tau2B
      set tIvB := B.hull taB tbB
      set kcIvB := B.mul (B.cos (B.mul muB tIvB)) (B.cos (B.mul deltaB tIvB))
      set kcAbsB := kcIvB.absMax
      set kcPosB := posPartB kcIvB
      set eTermB := B.exp (B.neg (B.scalePow2 (B.sq taB) (-1)))
      set iAddB := (B.mul (B.mul kcPosB wjB) eTermB).upperBall
      set iAcc' := (B.add iAcc iAddB).upperBall
      set hUbB := supLagrangePanelUb taB tbB dHiB lamB p.lobeX0
      set cjB := (B.mul kcAbsB wjB).upperBall
      cases hall : band (band iAcc'.ok hUbB.ok) cjB.ok
      · exfalso
        have hstep_b : (s4TailLoop muB deltaB tau2B dHiB taQ iAcc accTerms (p :: rest)).2.2.2 = false := by
          change (bsel (band (band (qPos taQ) (qLt taQ p.tHi)) (qNonneg p.lam))
            (bsel (band (band iAcc'.ok hUbB.ok) cjB.ok)
              (s4TailLoop muB deltaB tau2B dHiB p.tHi iAcc' ({ c := cjB, lam := lamB, H := hUbB } :: accTerms) rest)
              (badB, p.tHi, [], false))
            (badB, taQ, [], false)).2.2.2 = false
          rw [bsel_eq_left hstep, bsel_eq_right hall]
        rw [hstep_b] at hok; exact Bool.false_ne_true hok
      · have hres_eq : res =
            s4TailLoop muB deltaB tau2B dHiB p.tHi iAcc' ({ c := cjB, lam := lamB, H := hUbB } :: accTerms) rest := by
          change bsel (band (band (qPos taQ) (qLt taQ p.tHi)) (qNonneg p.lam))
            (bsel (band (band iAcc'.ok hUbB.ok) cjB.ok)
              (s4TailLoop muB deltaB tau2B dHiB p.tHi iAcc' ({ c := cjB, lam := lamB, H := hUbB } :: accTerms) rest)
              (badB, p.tHi, [], false))
            (badB, taQ, [], false) = _
          rw [bsel_eq_left hstep, bsel_eq_left hall]
        have hok_rec : (s4TailLoop muB deltaB tau2B dHiB p.tHi iAcc'
            ({ c := cjB, lam := lamB, H := hUbB } :: accTerms) rest).2.2.2 = true := by
          rw [← hres_eq]; exact hok
        obtain ⟨h1', hcj_ok⟩ := band_eq_true_iff.mp hall
        obtain ⟨hiAcc'_ok, hhUb_ok⟩ := band_eq_true_iff.mp h1'
        obtain ⟨hkcAbs_ok, hwj_ok'⟩ := B_mul_ok_parts (B_upperBall_ok_mp hcj_ok)
        obtain ⟨hadd_ok, hiAdd_ok⟩ := B_add_ok_parts (B_upperBall_ok_mp hiAcc'_ok)
        obtain ⟨hkw_ok, _⟩ := B_mul_ok_parts (B_upperBall_ok_mp hiAdd_ok)
        obtain ⟨hkcPos_ok, hwj_ok⟩ := B_mul_ok_parts hkw_ok
        have hwR_nn : 0 ≤ I_exp (ratReal taQ) (tau ^ 2) - I_exp (ratReal p.tHi) (tau ^ 2) :=
          sub_nonneg.mpr (I_exp_antitone_left hta_pos hta_lt_tb.le (sq_pos_of_pos hτ))
        have hwj_ub : I_exp (ratReal taQ) (tau ^ 2) - I_exp (ratReal p.tHi) (tau ^ 2) ≤ wjB.ubOf :=
          BUb_iExpDiffUb htaB htbB htau2B hwj_ok
        have hκa_ub : ∀ t ∈ Ioc (ratReal taQ) (ratReal p.tHi),
            |Real.cos (mu * t) * Real.cos (delta * t)| ≤ kcAbsB.ubOf := by
          intro t ht
          have htB := Bmem_hull_mem htaB htbB ht.1.le ht.2
          have hcs := Bmem_mul (Bmem_cos (Bmem_mul hmuB htB)) (Bmem_cos (Bmem_mul hdeltaB htB))
          exact B_absMax_sound hcs hkcAbs_ok
        have hκa_nn : 0 ≤ kcAbsB.ubOf := by
          have htmid := hta_lt_tb
          exact (abs_nonneg _).trans (hκa_ub (ratReal p.tHi) ⟨hta_lt_tb, le_rfl⟩)
        have hκp_ub : ∀ t ∈ Ioc (ratReal taQ) (ratReal p.tHi),
            Real.cos (mu * t) * Real.cos (delta * t) ≤ kcPosB.ubOf := by
          intro t ht
          have htB := Bmem_hull_mem htaB htbB ht.1.le ht.2
          have hcs := Bmem_mul (Bmem_cos (Bmem_mul hmuB htB)) (Bmem_cos (Bmem_mul hdeltaB htB))
          exact (le_max_left _ _).trans ((Bin_iff_Icc _ _).mp (Bmem_posPartB hcs hkcPos_ok)).2
        have hκp_nn : 0 ≤ kcPosB.ubOf := posPartB_ubOf_nonneg kcIvB hkcPos_ok
        have hcj_ub : kcAbsB.ubOf * (I_exp (ratReal taQ) (tau ^ 2) - I_exp (ratReal p.tHi) (tau ^ 2)) ≤
            cjB.ubOf := by
          rw [(B.upperBall_spec _).2.2]
          exact (mul_le_mul_of_nonneg_left hwj_ub hκa_nn).trans
            ((Bin_iff_Icc _ _).mp (Bmem_mul (Bmem_ubOf kcAbsB) (Bmem_ubOf wjB) (B_upperBall_ok_mp hcj_ok))).2
        have hiAdd_ub : BUb iAddB (kcPosB.ubOf *
            (I_exp (ratReal taQ) (tau ^ 2) - I_exp (ratReal p.tHi) (tau ^ 2)) *
              Real.exp (-(ratReal taQ ^ 2) / 2)) := by
          refine BUb_upperBall (fun _ => ?_)
          have heB : Bmem eTermB (Real.exp (-(ratReal taQ ^ 2) / 2)) := by
            have h := Bmem_exp (Bmem_neg (Bmem_half (Bmem_sq htaB)))
            have heq : -(ratReal taQ ^ 2 / 2) = -(ratReal taQ ^ 2) / 2 := (neg_div _ _).symm
            exact (congrArg (fun x => Bmem eTermB (Real.exp x)) heq).mp h
          have h1 := mul_le_mul_of_nonneg_left hwj_ub hκp_nn
          have h2 : kcPosB.ubOf * (I_exp (ratReal taQ) (tau ^ 2) - I_exp (ratReal p.tHi) (tau ^ 2)) *
              Real.exp (-(ratReal taQ ^ 2) / 2) ≤
              kcPosB.ubOf * wjB.ubOf * Real.exp (-(ratReal taQ ^ 2) / 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          exact h2.trans ((Bin_iff_Icc _ _).mp
            (Bmem_mul (Bmem_mul (Bmem_ubOf kcPosB) (Bmem_ubOf wjB)) heB (B_upperBall_ok_mp hiAdd_ok))).2
        have hiAcc'_ub : BUb iAcc' (iAccR + kcPosB.ubOf *
            (I_exp (ratReal taQ) (tau ^ 2) - I_exp (ratReal p.tHi) (tau ^ 2)) *
              Real.exp (-(ratReal taQ ^ 2) / 2)) :=
          BUb_upperBall (BUb_add hacc hiAdd_ub)
        have hH0 : ∀ t ∈ Ioc (ratReal taQ) (ratReal p.tHi), ∀ w, 0 < w → w ≤ δ ^ 2 →
            Real.cos (Real.sqrt w * t) ≠ 0 →
            Real.log |Real.cos (Real.sqrt w * t)| / w - ratReal p.lam * w ≤ hUbB.ubOf :=
          fun t ht w hw0 hwδ hcos =>
            BUb_supLagrangePanelUb htaB htbB hdHiB hlamB p.lobeX0 ⟨ht.1.le, ht.2⟩ hw0 hwδ hcos hhUb_ok
        let newTm : S4Term := { c := cjB, lam := lamB, H := hUbB }
        obtain ⟨tCuts_r, κα_r, κp_r, lam_r, H_r, ht0_r, htl_r, hp_r, hmono_r,
          hκα_nn_r, hκα_r, hκp_nn_r, hκp_r, hlam_r, hH_r, hbi_r, hlen_r,
          ⟨_, htm_r, hacc_r⟩⟩ :=
          ih p.tHi iAcc' (newTm :: accTerms) _ htb_pos_b hiAcc'_ub hok_rec
        set nxt := s4TailLoop muB deltaB tau2B dHiB p.tHi iAcc' (newTm :: accTerms) rest
        have hlen_top : res.2.2.1.length = (p :: rest).length + accTerms.length := by
          rw [hres_eq]; rw [hlen_r]; simp; omega
        let tCuts' : Fin ((p :: rest).length + 1) → ℝ :=
          Fin.cons (α := fun _ => ℝ) (ratReal taQ) tCuts_r
        let κα' : Fin (p :: rest).length → ℝ :=
          Fin.cons (α := fun _ => ℝ) kcAbsB.ubOf κα_r
        let κp' : Fin (p :: rest).length → ℝ :=
          Fin.cons (α := fun _ => ℝ) kcPosB.ubOf κp_r
        let lam' : Fin (p :: rest).length → ℝ :=
          Fin.cons (α := fun _ => ℝ) (ratReal p.lam) lam_r
        let H' : Fin (p :: rest).length → ℝ :=
          Fin.cons (α := fun _ => ℝ) hUbB.ubOf H_r
        refine ⟨tCuts', κα', κp', lam', H',
          rfl, ?_, by rw [hres_eq]; exact hp_r, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, hlen_top, ⟨hlen_top, ?_, ?_⟩⟩
        · rw [hres_eq]
          change tCuts' (Fin.last (rest.length + 1)) = _
          dsimp only [tCuts']
          rw [← Fin.succ_last, Fin.cons_succ]
          exact htl_r
        · intro j; exact Fin.cases (by simpa [tCuts', ht0_r] using hta_lt_tb) hmono_r j
        · intro j; exact Fin.cases hκa_nn hκα_nn_r j
        · intro j t ht; exact Fin.cases (by simpa [tCuts', κα', ht0_r] using hκa_ub t) (fun j' h => hκα_r j' t h) j ht
        · intro j; exact Fin.cases hκp_nn hκp_nn_r j
        · intro j t ht; exact Fin.cases (by simpa [tCuts', κp', ht0_r] using hκp_ub t) (fun j' h => hκp_r j' t h) j ht
        · intro j; exact Fin.cases hlam_nn hlam_r j
        · intro j t ht w hw0 hwδ hcos
          exact Fin.cases (fun h => hH0 t (by simpa [tCuts', ht0_r] using h) w hw0 hwδ hcos)
            (fun j' h => hH_r j' t h w hw0 hwδ hcos) j ht
        · rw [hres_eq]
          refine BUb_mono (le_of_eq ?_) hbi_r
          have hs := Fin.sum_univ_succ (n := rest.length) (fun j : Fin (rest.length + 1) =>
            κp' j *
              (I_exp (tCuts' j.castSucc) (tau ^ 2) - I_exp (tCuts' j.succ) (tau ^ 2)) *
              Real.exp (-(tCuts' j.castSucc ^ 2) / 2))
          refine (congrArg (iAccR + ·) hs).trans ?_
          have h0_eq : tCuts' (0 : Fin (rest.length + 1)).succ = ratReal p.tHi := by
            dsimp only [tCuts']
            rw [Fin.cons_succ, ht0_r]
          have h0_c : tCuts' (0 : Fin (rest.length + 1)).castSucc = ratReal taQ := rfl
          have h0_k : κp' 0 = kcPosB.ubOf := rfl
          simp only [h0_k, h0_c, h0_eq]
          have hsucc_eq : ∀ i : Fin rest.length,
              κp' i.succ * (I_exp (tCuts' i.succ.castSucc) (tau ^ 2) - I_exp (tCuts' i.succ.succ) (tau ^ 2)) *
                Real.exp (-(tCuts' i.succ.castSucc ^ 2) / 2) =
              κp_r i * (I_exp (tCuts_r i.castSucc) (tau ^ 2) - I_exp (tCuts_r i.succ) (tau ^ 2)) *
                Real.exp (-(tCuts_r i.castSucc ^ 2) / 2) := fun _ => rfl
          simp only [hsucc_eq]
          exact (add_assoc _ _ _).symm
        · intro j
          have hl : res.2.2.1 = nxt.2.2.1 := congrArg (fun x => x.2.2.1) hres_eq
          refine Fin.cases ?_ (fun j' => ?_) j
          · have h0 := hacc_r ⟨0, by simp⟩
            simp only [List.getElem_cons_zero, add_zero] at h0
            have hget := list_getElem_congr hl
              (show (p :: rest).length - 1 - (0 : Fin (p :: rest).length).1 = rest.length by simp)
              (by rw [hlen_top]; simp; omega) (by rw [hlen_r]; simp)
            have hsucc0 : tCuts' (0 : Fin (rest.length + 1)).succ = ratReal p.tHi := by
              dsimp only [tCuts']
              rw [Fin.cons_succ, ht0_r]
            have hcast0 : tCuts' (0 : Fin (rest.length + 1)).castSucc = ratReal taQ := rfl
            have hka0 : κα' 0 = kcAbsB.ubOf := rfl
            have hlam0 : lam' 0 = ratReal p.lam := rfl
            have hH0_eq : H' 0 = hUbB.ubOf := rfl
            rw [hget, h0, hsucc0, hcast0, hka0, hlam0, hH0_eq]
            exact ⟨hcj_ok, hcj_ub, hlamB, hhUb_ok, le_rfl⟩
          · have h' := htm_r j'
            have hget := list_getElem_congr hl
              (show (p :: rest).length - 1 - j'.succ.1 = rest.length - 1 - j'.1 by simp; omega)
              (by rw [hlen_top]; simp; omega) (by rw [hlen_r]; simp; omega)
            rw [hget]
            exact h'
        · intro m
          have hl : res.2.2.1 = nxt.2.2.1 := congrArg (fun x => x.2.2.1) hres_eq
          have h := hacc_r ⟨m.1 + 1, by simp⟩
          have hget := list_getElem_congr hl
            (show (p :: rest).length + m.1 = rest.length + (m.1 + 1) by simp; omega)
            (by rw [hlen_top]; omega) (by rw [hlen_r]; simp)
          rw [hget]
          simpa only [List.getElem_cons_succ] using h

private lemma buildS4Model_mBody_bound {mu delta α_body δ : ℝ}
    {muB deltaB alphaBodyB tCapB tCutB : B} {nBody : ℕ}
    (hnBody_pos : 0 < nBody) (hδ_pos : 0 < δ) (hα_pos : 0 < α_body) (htCap_pos : 0 < tCapB.lbOf)
    (hmuB : Bmem muB mu) (hdeltaB : Bmem deltaB delta) (hα_mem : Bmem alphaBodyB α_body)
    (htCutB : Bmem tCutB (Real.pi / (2 * δ))) :
    let useCap := B.lt tCapB tCutB
    let tBR : ℝ := if useCap = true then tCapB.lbOf else Real.pi / (2 * δ)
    let dtR : ℝ := tBR / nBody
    let dt := B.div (bsel useCap tCapB tCutB) (B.ofInt (Int.ofNat nBody))
    let bodySum := s4BodyLoop dt muB deltaB alphaBodyB 0 nBody B.zero B.zero
    let bodyTail := bsel useCap (B.mul (r1TailB alphaBodyB tCapB) inv12B) B.zero
    let mBodyHi := (B.mul twoOverPiB (B.add bodySum bodyTail)).upperBall
    mBodyHi.ok = true →
      0 < tBR ∧ tBR ≤ Real.pi / (2 * δ) ∧ 0 < dtR ∧
      ∃ κ_b : Fin nBody → ℝ,
        (∀ k, 0 ≤ κ_b k) ∧
        (∀ k : Fin nBody, ∀ t ∈ Ioc ((↑k.1 : ℝ) * dtR) ((↑(k.1 + 1) : ℝ) * dtR),
          Real.cos (mu * t) * Real.cos (delta * t) ≤ κ_b k) ∧
        0 ≤ mBodyHi.ubOf ∧
        (2 / Real.pi) *
          ((∑ k : Fin nBody, (1 / 12 : ℝ) * κ_b k *
            (M1_antideriv α_body ((↑(k.1 + 1) : ℝ) * dtR) -
              M1_antideriv α_body ((↑k.1 : ℝ) * dtR))) +
           if tBR < Real.pi / (2 * δ) then
             (1 / 12 : ℝ) * ∫ t in Ioi tBR, t ^ 2 * Real.exp (-(α_body * t ^ 2) / 2)
           else 0) ≤ mBodyHi.ubOf := by
  intro useCap tBR dtR dt bodySum bodyTail mBodyHi hmBody_ok
  have htBR_mem : Bmem (bsel useCap tCapB tCutB) tBR := by
    by_cases hu : useCap = true
    · rw [bsel_eq_left hu]; simpa [tBR, hu] using Bmem_lbOf tCapB
    · have huf : useCap = false := Bool.eq_false_iff.mpr hu
      rw [bsel_eq_right huf]; simpa [tBR, huf] using htCutB
  have htBR_pos : 0 < tBR := by
    by_cases hu : useCap = true
    · simpa [tBR, hu] using htCap_pos
    · have huf : useCap = false := Bool.eq_false_iff.mpr hu
      simp only [tBR, huf, Bool.false_eq_true, ↓reduceIte]; positivity
  have htBR_le : tBR ≤ Real.pi / (2 * δ) := by
    by_cases hu : useCap = true
    · simp only [tBR, hu, ↓reduceIte]; exact (B.lt_sound hu (Bmem_lbOf tCapB) htCutB).le
    · have huf : useCap = false := Bool.eq_false_iff.mpr hu
      simp only [tBR, huf, Bool.false_eq_true, ↓reduceIte, le_rfl]
  have hdtR_pos : 0 < dtR := div_pos htBR_pos (Nat.cast_pos.mpr hnBody_pos)
  have hdtB : Bmem dt dtR := Bmem_div htBR_mem (Bmem_ofNat' nBody)
  have hm1_0 : Bmem B.zero (M1_antideriv α_body ((↑(0 : ℕ) : ℝ) * dtR)) := by
    have : M1_antideriv α_body ((↑(0 : ℕ) : ℝ) * dtR) = 0 := by
      simp [M1_antideriv, erfReal, erfIntReal]
    rw [this]; exact Bmem_zero
  obtain ⟨κ_b, hκb_nn, hκb_ub, hbodySum_ub⟩ :=
    BUb_s4BodyLoop hdtR_pos hα_pos hdtB hmuB hdeltaB hα_mem nBody 0 hm1_0
      (BUb_of_Bmem Bmem_zero)
  simp only [zero_add] at hκb_ub hbodySum_ub
  have hbodyTail_ub : BUb bodyTail
      (if tBR < Real.pi / (2 * δ) then
        (1 / 12 : ℝ) * ∫ t in Ioi tBR, t ^ 2 * Real.exp (-(α_body * t ^ 2) / 2)
      else 0) := by
    refine BUb_bsel (fun hu => ?_) (fun huf => ?_)
    · have hlt : tBR < Real.pi / (2 * δ) := by
        simp only [tBR, hu, ↓reduceIte]
        exact B.lt_sound hu (Bmem_lbOf tCapB) htCutB
      rw [if_pos hlt]
      have heq : tBR = tCapB.lbOf := by simp [tBR, hu]
      rw [heq]
      have hr := Bmem_mul (Bmem_r1TailB hα_mem (Bmem_lbOf tCapB)) Bmem_inv12B
      rw [mul_comm _ (1 / 12 : ℝ)] at hr
      exact BUb_of_Bmem hr
    · have heq : tBR = Real.pi / (2 * δ) := by simp [tBR, huf]
      rw [heq, if_neg (lt_irrefl _)]; exact BUb_of_Bmem Bmem_zero
  have hmBody_ub : (2 / Real.pi) *
      ((∑ k : Fin nBody, (1 / 12 : ℝ) * κ_b k *
        (M1_antideriv α_body ((↑(k.1 + 1) : ℝ) * dtR) -
          M1_antideriv α_body ((↑k.1 : ℝ) * dtR))) +
       if tBR < Real.pi / (2 * δ) then
         (1 / 12 : ℝ) * ∫ t in Ioi tBR, t ^ 2 * Real.exp (-(α_body * t ^ 2) / 2)
       else 0) ≤ mBodyHi.ubOf :=
    BUb_upperBall (BUb_mul_const_left Bmem_twoOverPiB (by positivity) (BUb_add hbodySum_ub hbodyTail_ub)) hmBody_ok
  have hmBody_nn : 0 ≤ mBodyHi.ubOf := by
    have hs_nn : 0 ≤ (2 / Real.pi) *
        ((∑ k : Fin nBody, (1 / 12 : ℝ) * κ_b k *
          (M1_antideriv α_body ((↑(k.1 + 1) : ℝ) * dtR) -
            M1_antideriv α_body ((↑k.1 : ℝ) * dtR))) +
         if tBR < Real.pi / (2 * δ) then
           (1 / 12 : ℝ) * ∫ t in Ioi tBR, t ^ 2 * Real.exp (-(α_body * t ^ 2) / 2)
         else 0) := by
      refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
      · refine Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (by positivity) (hκb_nn k)) ?_
        rw [← M1_antideriv_diff hα_pos (by positivity)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k.1) hdtR_pos.le)]
        exact setIntegral_nonneg measurableSet_Ioc fun t _ =>
          mul_nonneg (sq_nonneg t) (Real.exp_pos _).le
      · split_ifs
        · exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t _ =>
            mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)
        · exact le_rfl
    exact hs_nn.trans hmBody_ub
  exact ⟨htBR_pos, htBR_le, hdtR_pos, κ_b, hκb_nn, hκb_ub, hmBody_nn, hmBody_ub⟩

/-- Exact `S4Model` soundness linking `buildS4Model` to `S4Lagrange.s4_lagrange_Fcap_bound`! -/
theorem buildS4Model_sound {dHiB : B} {muQ deltaQ tauQ t0Q : QPair} {nBody : ℕ}
    {tCapB : B} {panels : List S4TailPanel}
    (hm : (buildS4Model dHiB muQ deltaQ tauQ nBody tCapB t0Q panels).ok = true) :
    let m := buildS4Model dHiB muQ deltaQ tauQ nBody tCapB t0Q panels
    ∃ (lamR : Fin m.terms.length → ℝ),
      0 < dHiB.ubOf ∧ 0 ≤ ratReal muQ ∧ 0 < ratReal tauQ ∧
      m.gHi.ok = true ∧ m.mBodyHi.ok = true ∧ m.iExpTot.ok = true ∧
      0 ≤ m.mBodyHi.ubOf ∧
      (∀ j : Fin m.terms.length,
        (m.terms[j.1]).c.ok = true ∧ (m.terms[j.1]).H.ok = true ∧
        0 ≤ (m.terms[j.1]).c.ubOf ∧ 0 ≤ lamR j ∧ Bmem (m.terms[j.1]).lam (lamR j)) ∧
      gaussExpect (Phi2pt (ratReal muQ) (ratReal deltaQ) (ratReal tauQ)) ≤ m.gHi.ubOf ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ),
        (∑ j : ι, u j ^ 2 = 1) → (∀ j, |u j| ≤ dHiB.ubOf) →
        E (fun x => Phi2pt (ratReal muQ) (ratReal deltaQ) (ratReal tauQ) (radSum u x)) -
          gaussExpect (Phi2pt (ratReal muQ) (ratReal deltaQ) (ratReal tauQ)) ≤
          F_cap m.mBodyHi.ubOf m.iExpTot.ubOf
            (fun j => (m.terms[j.1]).c.ubOf) lamR (fun j => (m.terms[j.1]).H.ubOf)
            (∑ j : ι, u j ^ 4) := by
  intro m
  set muB := qToB muQ
  set deltaB := qToB deltaQ
  set tauB := qToB tauQ
  set t0B := qToB t0Q
  set tCutB := B.div B.halfPiBall dHiB
  set alphaBodyB := (B.add (B.sub B.one (B.mul q3_5B (B.sq dHiB))) (B.sq tauB)).lowerBall
  cases hokB : band (band (B.pos dHiB) (band (qNonneg muQ) (band (qOk deltaQ) (qPos tauQ))))
      (band (band (Nat.blt 0 nBody) (B.pos alphaBodyB))
            (band (band (qPos t0Q) (B.le t0B tCutB)) (B.pos tCapB)))
  · exfalso
    have hbad : m = { gHi := badB, mBodyHi := badB, iExpTot := badB, terms := [], ok := false } :=
      bsel_eq_right hokB
    have hm_false : m.ok = false := congrArg S4Model.ok hbad
    exact absurd (hm_false.symm.trans hm) Bool.false_ne_true
  · set gHi := (g2ptB muB deltaB tauB).upperBall
    set useCap := B.lt tCapB tCutB
    set tB := bsel useCap tCapB tCutB
    set dt := B.div tB (B.ofInt (Int.ofNat nBody))
    set bodySum := s4BodyLoop dt muB deltaB alphaBodyB 0 nBody B.zero B.zero
    set bodyTail := bsel useCap (B.mul (r1TailB alphaBodyB tCapB) inv12B) B.zero
    set mBodyHi := (B.mul twoOverPiB (B.add bodySum bodyTail)).upperBall
    rcases htail : s4TailLoop muB deltaB (B.sq tauB) dHiB t0Q B.zero [] panels with
      ⟨iAcc, tLastQ, termsList, tOk⟩
    have hm_eq_step : m =
        (let (a, b, c, d) := s4TailLoop muB deltaB (B.sq tauB) dHiB t0Q B.zero [] panels
         let tLast := qToB b
         let iExpTot := (B.add (B.add a (iExpUb tLast (B.add B.one (B.sq tauB))))
                           (iExpUb tLast (B.sq tauB))).upperBall
         { gHi := gHi, mBodyHi := mBodyHi, iExpTot := iExpTot, terms := c,
           ok := band (band (band gHi.ok mBodyHi.ok) d) (band (B.le tCutB tLast) iExpTot.ok) }) :=
      bsel_eq_left hokB
    have hm_gHi : m.gHi = gHi := by
      have h := congrArg S4Model.gHi hm_eq_step
      rw [htail] at h; exact h
    have hm_mBodyHi : m.mBodyHi = mBodyHi := by
      have h := congrArg S4Model.mBodyHi hm_eq_step
      rw [htail] at h; exact h
    have hm_iExpTot : m.iExpTot = (B.add (B.add iAcc (iExpUb (qToB tLastQ) (B.add B.one (B.sq tauB))))
        (iExpUb (qToB tLastQ) (B.sq tauB))).upperBall := by
      have h := congrArg S4Model.iExpTot hm_eq_step
      rw [htail] at h; exact h
    have hm_terms : m.terms = termsList := by
      have h := congrArg S4Model.terms hm_eq_step
      rw [htail] at h; exact h
    have hm_unfold : band (band (band gHi.ok mBodyHi.ok) tOk)
        (band (B.le tCutB (qToB tLastQ))
          (B.add (B.add iAcc (iExpUb (qToB tLastQ) (B.add B.one (B.sq tauB))))
            (iExpUb (qToB tLastQ) (B.sq tauB))).upperBall.ok) = true := by
      have h := congrArg S4Model.ok hm_eq_step
      rw [htail] at h; exact h.symm.trans hm
    obtain ⟨hL, hR⟩ := band_eq_true_iff.mp hokB
    obtain ⟨hpd, hq1⟩ := band_eq_true_iff.mp hL
    obtain ⟨hmu_nn_b, hq2⟩ := band_eq_true_iff.mp hq1
    obtain ⟨hdelta_ok, htau_pos_b⟩ := band_eq_true_iff.mp hq2
    obtain ⟨hR1, hR2⟩ := band_eq_true_iff.mp hR
    obtain ⟨hnBody_b, hpα⟩ := band_eq_true_iff.mp hR1
    obtain ⟨ht0_pair, hptCap⟩ := band_eq_true_iff.mp hR2
    obtain ⟨ht0_pos_b, ht0_le_cut⟩ := band_eq_true_iff.mp ht0_pair
    obtain ⟨hd_ok, hdLo_pos⟩ := B_pos_ok hpd
    set δ : ℝ := dHiB.ubOf
    have hδ_pos : 0 < δ := hdLo_pos.trans_le (B_lbOf_le_ubOf dHiB)
    have hμ_nn : 0 ≤ ratReal muQ := (qNonneg_sound hmu_nn_b).2
    have hτ_pos : 0 < ratReal tauQ := (qPos_sound htau_pos_b).2
    have hmuB : Bmem muB (ratReal muQ) := Bmem_qToB muQ
    have hdeltaB : Bmem deltaB (ratReal deltaQ) := Bmem_qToB deltaQ
    have htauB : Bmem tauB (ratReal tauQ) := Bmem_qToB tauQ
    have htau2B : Bmem (B.sq tauB) (ratReal tauQ ^ 2) := Bmem_sq htauB
    have ht0_pos : 0 < ratReal t0Q := (qPos_sound ht0_pos_b).2
    have ht0B : Bmem t0B (ratReal t0Q) := Bmem_qToB t0Q
    have hdHiB : Bmem dHiB δ := Bmem_ubOf dHiB
    have htCutB : Bmem tCutB (Real.pi / (2 * δ)) := by
      have h := Bmem_div Bmem_halfPiBall hdHiB
      rwa [show Real.pi / 2 / δ = Real.pi / (2 * δ) by ring] at h
    have ht0_le : ratReal t0Q ≤ Real.pi / (2 * δ) := B.le_sound ht0_le_cut ht0B htCutB
    have hnBody_pos : 0 < nBody := by simpa [Nat.blt_eq] using hnBody_b
    obtain ⟨hα_ok, hα_pos⟩ := B_pos_ok hpα
    set α_body : ℝ := alphaBodyB.lbOf
    have hα_mem : Bmem alphaBodyB α_body := Bmem_lbOf alphaBodyB
    have hα_le : α_body ≤ 1 - (3 / 5 : ℝ) * δ ^ 2 + ratReal tauQ ^ 2 := by
      have hm_raw : Bmem (B.add (B.sub B.one (B.mul q3_5B (B.sq dHiB))) (B.sq tauB))
          (1 - (3 / 5 : ℝ) * δ ^ 2 + ratReal tauQ ^ 2) :=
        Bmem_add (Bmem_sub Bmem_one (Bmem_mul Bmem_q3_5B (Bmem_sq hdHiB))) htau2B
      have hraw_ok : (B.add (B.sub B.one (B.mul q3_5B (B.sq dHiB))) (B.sq tauB)).ok = true := by
        rw [← (B.lowerBall_spec _).1]; exact hα_ok
      have he := ((Bin_iff_Icc _ _).mp (hm_raw hraw_ok)).1
      rwa [← (B.lowerBall_spec _).2.1] at he
    have hfl := hm_unfold
    obtain ⟨hfl1, hfl2⟩ := band_eq_true_iff.mp hfl
    obtain ⟨hfl11, htOk⟩ := band_eq_true_iff.mp hfl1
    obtain ⟨hgHi_ok, hmBody_ok⟩ := band_eq_true_iff.mp hfl11
    obtain ⟨htailEnd_ok, hiExp_ok⟩ := band_eq_true_iff.mp hfl2
    have hgHi_ub : gaussExpect (Phi2pt (ratReal muQ) (ratReal deltaQ) (ratReal tauQ)) ≤
        (g2ptB muB deltaB tauB).upperBall.ubOf := by
      rw [(B.upperBall_spec (g2ptB muB deltaB tauB)).2.2]
      exact ((Bin_iff_Icc _ _).mp (Bmem_g2ptB hmuB hdeltaB htauB (B_upperBall_ok_mp hgHi_ok))).2
    -- Tail panels:
    obtain ⟨tCuts, κα, κp, lamR_fwd, HR_fwd, ht0_eq, htl_eq, htLast_pos_b, ht_mono,
      hκα_nn, hκα, hκp_nn, hκp, hlam_nn, hH_fwd, hiAcc_ub, hlen_eq, ⟨_, htm_spec_raw, _⟩⟩ :=
      s4TailLoop_spec hδ_pos hτ_pos hmuB hdeltaB htau2B hdHiB panels t0Q B.zero [] 0
        ht0_pos_b (BUb_of_Bmem Bmem_zero) (by rw [htail]; exact htOk)
    have htl_res1 : (s4TailLoop muB deltaB (B.sq tauB) dHiB t0Q B.zero [] panels).1 = iAcc :=
      congrArg Prod.fst htail
    have htl_res2 : (s4TailLoop muB deltaB (B.sq tauB) dHiB t0Q B.zero [] panels).2.1 = tLastQ :=
      congrArg (fun x => x.2.1) htail
    have htl_res3 : (s4TailLoop muB deltaB (B.sq tauB) dHiB t0Q B.zero [] panels).2.2.1 = termsList :=
      congrArg (fun x => x.2.2.1) htail
    rw [htl_res1, zero_add] at hiAcc_ub
    rw [htl_res2] at htl_eq htLast_pos_b
    rw [htl_res3, List.length_nil, add_zero] at hlen_eq
    have htm_spec : ∀ j : Fin panels.length,
        let tm := termsList[panels.length - 1 - j.1]'(by rw [hlen_eq]; omega)
        tm.c.ok = true ∧
        κα j * (I_exp (tCuts j.castSucc) (ratReal tauQ ^ 2) - I_exp (tCuts j.succ) (ratReal tauQ ^ 2)) ≤ tm.c.ubOf ∧
        Bmem tm.lam (lamR_fwd j) ∧ tm.H.ok = true ∧ HR_fwd j ≤ tm.H.ubOf := fun j => by
      have hsp := htm_spec_raw j
      have hlen_raw : (s4TailLoop muB deltaB (B.sq tauB) dHiB t0Q B.zero [] panels).2.2.1.length = panels.length := by
        rw [htl_res3, hlen_eq]
      have hg : (s4TailLoop muB deltaB (B.sq tauB) dHiB t0Q B.zero [] panels).2.2.1[panels.length - 1 - j.1]'(by rw [hlen_raw]; omega) =
          termsList[panels.length - 1 - j.1]'(by rw [hlen_eq]; omega) :=
        list_getElem_congr htl_res3 rfl _ _
      rwa [hg] at hsp
    have htLastB : Bmem (qToB tLastQ) (ratReal tLastQ) := Bmem_qToB tLastQ
    have htEnd : Real.pi / (2 * δ) ≤ ratReal tLastQ := B.le_sound htailEnd_ok htCutB htLastB
    have hiExp_ub : (∑ j : Fin panels.length,
        κp j * (I_exp (tCuts j.castSucc) (ratReal tauQ ^ 2) - I_exp (tCuts j.succ) (ratReal tauQ ^ 2)) *
          Real.exp (-(tCuts j.castSucc ^ 2) / 2)) +
        I_exp (ratReal tLastQ) (1 + ratReal tauQ ^ 2) + I_exp (ratReal tLastQ) (ratReal tauQ ^ 2) ≤
        m.iExpTot.ubOf := by
      have hr1 := BUb_iExpUb htLastB (Bmem_add Bmem_one htau2B)
      have hr2 := BUb_iExpUb htLastB htau2B
      rw [hm_iExpTot]
      exact BUb_upperBall (BUb_add (BUb_add hiAcc_ub hr1) hr2) hiExp_ok
    -- Reversed indexing `j ↦ panels.length - 1 - j`:
    have htm_len : m.terms.length = panels.length := by rw [hm_terms]; exact hlen_eq
    let rev (i : Fin m.terms.length) : Fin panels.length :=
      ⟨panels.length - 1 - i.1, by have := i.2; omega⟩
    let lamR : Fin m.terms.length → ℝ := fun i => lamR_fwd (rev i)
    -- Body panel cuts (via factored `buildS4Model_mBody_bound`):
    obtain ⟨_, htCap_pos⟩ := B_pos_ok hptCap
    set tBR : ℝ := if useCap = true then tCapB.lbOf else Real.pi / (2 * δ)
    set dtR : ℝ := tBR / nBody
    obtain ⟨_, htBR_le, hdtR_pos, κ_b, hκb_nn, hκb_ub, hmBody_nn', hmBody_ub'⟩ :=
      buildS4Model_mBody_bound hnBody_pos hδ_pos hα_pos htCap_pos hmuB hdeltaB hα_mem htCutB hmBody_ok
    have hmBody_ub : (2 / Real.pi) *
        ((∑ k : Fin nBody, (1 / 12 : ℝ) * κ_b k *
          (M1_antideriv α_body ((↑(k.1 + 1) : ℝ) * dtR) -
            M1_antideriv α_body ((↑k.1 : ℝ) * dtR))) +
         if tBR < Real.pi / (2 * δ) then
           (1 / 12 : ℝ) * ∫ t in Ioi tBR, t ^ 2 * Real.exp (-(α_body * t ^ 2) / 2)
         else 0) ≤ m.mBodyHi.ubOf := by
      rw [hm_mBodyHi]; exact hmBody_ub'
    have hmBody_nn : 0 ≤ m.mBodyHi.ubOf := by rw [hm_mBodyHi]; exact hmBody_nn'
    refine ⟨lamR, hδ_pos, hμ_nn, hτ_pos,
      by rw [hm_gHi]; exact hgHi_ok, by rw [hm_mBodyHi]; exact hmBody_ok,
      by rw [hm_iExpTot]; exact hiExp_ok, hmBody_nn, ?_,
      by rw [hm_gHi]; exact hgHi_ub, ?_⟩
    · intro i
      have hsp := htm_spec (rev i)
      have hidx : panels.length - 1 - (rev i).1 = i.1 := by dsimp [rev]; omega
      have hceq : m.terms[i.1] = termsList[panels.length - 1 - (rev i).1]'(by rw [hlen_eq]; omega) :=
        list_getElem_congr hm_terms hidx.symm _ _
      have hw_nn : 0 ≤ κα (rev i) *
          (I_exp (tCuts (rev i).castSucc) (ratReal tauQ ^ 2) -
            I_exp (tCuts (rev i).succ) (ratReal tauQ ^ 2)) :=
        mul_nonneg (hκα_nn (rev i)) (sub_nonneg.mpr (I_exp_antitone_left
          (by
            have : tCuts 0 ≤ tCuts (rev i).castSucc := by
              have hinc : Monotone tCuts := Fin.monotone_iff_le_succ.mpr fun j => (ht_mono j).le
              exact hinc (Fin.zero_le _)
            exact ht0_pos.trans_le (ht0_eq ▸ this))
          (ht_mono (rev i)).le (sq_pos_of_pos hτ_pos)))
      rw [hceq]
      exact ⟨hsp.1, hsp.2.2.2.1, hw_nn.trans hsp.2.1, hlam_nn (rev i), hsp.2.2.1⟩
    · intro ι _ _ u hnorm hcap
      set sCuts : Fin (nBody + 1) → ℝ := fun k => (↑k.1 : ℝ) * dtR
      have hlast_eq : sCuts (Fin.last nBody) = tBR := by
        dsimp only [sCuts, dtR]
        simp [mul_div_cancel₀ tBR (Nat.cast_ne_zero.mpr hnBody_pos.ne')]
      have hbase := s4_lagrange_Fcap_bound u hδ_pos hτ_pos hnorm hcap hα_pos hα_le
        sCuts κ_b (by simp [sCuts])
        (fun k => mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k.1) hdtR_pos.le)
        (by rw [hlast_eq]; exact htBR_le)
        hκb_nn hκb_ub
        tCuts lamR_fwd κα κp HR_fwd
        (ht0_eq ▸ ht0_pos) (ht0_eq ▸ ht0_le)
        (fun j => (ht_mono j).le) (htl_eq ▸ htEnd)
        hκα_nn hκα hκp_nn hκp hH_fwd
      dsimp only at hbase
      rw [hlast_eq, htl_eq] at hbase
      refine hbase.trans ?_
      unfold F_cap
      have hS_nn : 0 ≤ ∑ j : ι, u j ^ 4 := Finset.sum_nonneg fun j _ => by positivity
      refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right hmBody_ub hS_nn) hiExp_ub) ?_
      -- Re-index `Fin panels.length` ↔ `Fin m.terms.length` via involution `rev`:
      let e : Fin m.terms.length ≃ Fin panels.length :=
        { toFun := rev
          invFun := fun j => ⟨panels.length - 1 - j.1, by omega⟩
          left_inv := fun i => by ext; dsimp [rev]; omega
          right_inv := fun j => by ext; dsimp [rev]; omega }
      rw [← Equiv.sum_comp e]
      refine Finset.sum_le_sum fun i _ => ?_
      have hsp := htm_spec (rev i)
      have hidx : panels.length - 1 - (rev i).1 = i.1 := by dsimp [rev]; omega
      have hceq : m.terms[i.1] = termsList[panels.length - 1 - (rev i).1]'(by rw [hlen_eq]; omega) :=
        list_getElem_congr hm_terms hidx.symm _ _
      dsimp only
      rw [hceq]
      refine mul_le_mul hsp.2.1 ?_ ?_ (by
        have hw_nn : 0 ≤ κα (rev i) *
            (I_exp (tCuts (rev i).castSucc) (ratReal tauQ ^ 2) -
              I_exp (tCuts (rev i).succ) (ratReal tauQ ^ 2)) :=
          mul_nonneg (hκα_nn (rev i)) (sub_nonneg.mpr (I_exp_antitone_left
            (by
              have hinc : Monotone tCuts := Fin.monotone_iff_le_succ.mpr fun j => (ht_mono j).le
              exact ht0_pos.trans_le (ht0_eq ▸ hinc (Fin.zero_le _)))
            (ht_mono (rev i)).le (sq_pos_of_pos hτ_pos)))
        exact hw_nn.trans hsp.2.1)
      · exact min_le_min_left 1 (Real.exp_le_exp.mpr (add_le_add le_rfl hsp.2.2.2.2))
      · exact le_min zero_le_one (Real.exp_pos _).le

/-- Soundness of `evalFcapUb`: upper-bounds `F_cap m.mBodyHi.ubOf m.iExpTot.ubOf cR lamR HR S`. -/
theorem BUb_evalFcapTermsUb {sB : B} {S : ℝ} (hs : Bmem sB S) :
    ∀ (tms : List S4Term) (lamR : Fin tms.length → ℝ) (acc : B) (accR : ℝ),
      (∀ j : Fin tms.length, (tms[j.1]).c.ok = true ∧ (tms[j.1]).H.ok = true ∧
        0 ≤ (tms[j.1]).c.ubOf ∧ Bmem (tms[j.1]).lam (lamR j)) →
      BUb acc accR →
      BUb (evalFcapTermsUb sB tms acc)
        (accR + ∑ j : Fin tms.length, (tms[j.1]).c.ubOf *
          min 1 (Real.exp (lamR j * S + (tms[j.1]).H.ubOf))) := by
  intro tms
  induction tms with
  | nil =>
    intro lamR acc accR _ hacc
    simpa [evalFcapTermsUb] using hacc
  | cons tm rest ih =>
    intro lamR acc accR hinfo hacc
    unfold evalFcapTermsUb
    have h0 := hinfo ⟨0, by simp⟩
    simp only [List.getElem_cons_zero] at h0
    set argB := B.add (B.mul tm.lam sB) tm.H
    have hargB : Bmem argB (lamR ⟨0, by simp⟩ * S + tm.H.ubOf) :=
      Bmem_add (Bmem_mul h0.2.2.2 hs) (Bmem_ubOf tm.H)
    set facB := bsel (B.nonneg argB) B.one (bestUb (B.exp argB) B.one)
    have hfacB : BUb facB (min 1 (Real.exp (lamR ⟨0, by simp⟩ * S + tm.H.ubOf))) := by
      refine BUb_bsel (fun _ => BUb_mono (min_le_left _ _) (BUb_of_Bmem Bmem_one)) (fun _ =>
        BUb_bestUb
          (BUb_mono (min_le_right _ _) (BUb_of_Bmem (Bmem_exp hargB)))
          (BUb_mono (min_le_left _ _) (BUb_of_Bmem Bmem_one)))
    have htermB : BUb (B.mul tm.c facB).upperBall
        (tm.c.ubOf * min 1 (Real.exp (lamR ⟨0, by simp⟩ * S + tm.H.ubOf))) := by
      refine BUb_upperBall (fun hok => ?_)
      obtain ⟨_, hf_ok⟩ := B_mul_ok_parts hok
      exact (mul_le_mul_of_nonneg_left (hfacB hf_ok) h0.2.2.1).trans
        ((Bin_iff_Icc _ _).mp (Bmem_mul (Bmem_ubOf tm.c) (Bmem_ubOf facB) hok)).2
    have hrec := ih (fun j => lamR ⟨j.1 + 1, by simp⟩)
      (B.add acc (B.mul tm.c facB).upperBall).upperBall
      (accR + tm.c.ubOf * min 1 (Real.exp (lamR ⟨0, by simp⟩ * S + tm.H.ubOf)))
      (fun j => hinfo ⟨j.1 + 1, by simp⟩)
      (BUb_upperBall (BUb_add hacc htermB))
    refine BUb_mono (le_of_eq ?_) hrec
    have heq : (∑ j : Fin (tm :: rest).length,
          (tm :: rest)[j.1].c.ubOf * min 1 (Real.exp (lamR j * S + (tm :: rest)[j.1].H.ubOf))) =
        tm.c.ubOf * min 1 (Real.exp (lamR ⟨0, by simp⟩ * S + tm.H.ubOf)) +
          ∑ j : Fin rest.length,
            rest[j.1].c.ubOf * min 1 (Real.exp (lamR ⟨j.1 + 1, by simp⟩ * S + rest[j.1].H.ubOf)) :=
      Fin.sum_univ_succ (n := rest.length) (fun j : Fin (rest.length + 1) =>
        (tm :: rest)[j.1].c.ubOf * min 1 (Real.exp (lamR j * S + (tm :: rest)[j.1].H.ubOf)))
    exact (congrArg (accR + ·) heq).trans (add_assoc _ _ _).symm

theorem BUb_evalFcapUb {m : S4Model} {lamR : Fin m.terms.length → ℝ} {sB : B} {S : ℝ}
    (hs : Bmem sB S)
    (hinfo : ∀ j : Fin m.terms.length, (m.terms[j.1]).c.ok = true ∧ (m.terms[j.1]).H.ok = true ∧
      0 ≤ (m.terms[j.1]).c.ubOf ∧ Bmem (m.terms[j.1]).lam (lamR j)) :
    BUb (evalFcapUb m sB)
      (F_cap m.mBodyHi.ubOf m.iExpTot.ubOf
        (fun j => (m.terms[j.1]).c.ubOf) lamR (fun j => (m.terms[j.1]).H.ubOf) S) := by
  unfold evalFcapUb
  cases hc : band m.ok (B.nonneg sB) <;> simp only [bsel]
  · exact BUb_badB _
  · have hbase : BUb (B.add (B.mul m.mBodyHi sB) m.iExpTot).upperBall
        (m.mBodyHi.ubOf * S + m.iExpTot.ubOf) :=
      BUb_upperBall (BUb_add (BUb_of_Bmem (Bmem_mul (Bmem_ubOf m.mBodyHi) hs))
        (BUb_of_Bmem (Bmem_ubOf m.iExpTot)))
    unfold F_cap
    exact BUb_evalFcapTermsUb hs m.terms lamR _ _ hinfo hbase

/-- Soundness of `evalFtildeDiffTermsUb`: zero straddle gap! -/
private lemma BUb_evalFtildeDiffTermsUb {s0B s1B : B} {S0 S1 : ℝ}
    (hs0 : Bmem s0B S0) (hs1 : Bmem s1B S1) :
    ∀ (tms : List S4Term) (lamR : Fin tms.length → ℝ) (acc : B) (accR : ℝ),
      (∀ j : Fin tms.length, (tms[j.1]).c.ok = true ∧ (tms[j.1]).H.ok = true ∧
        0 ≤ (tms[j.1]).c.ubOf ∧ Bmem (tms[j.1]).lam (lamR j)) →
      BUb acc accR →
      BUb (evalFtildeDiffTermsUb s0B s1B tms acc)
        (accR + ∑ j : Fin tms.length,
          if 0 ≤ lamR j * S0 + (tms[j.1]).H.ubOf then (0 : ℝ)
          else (tms[j.1]).c.ubOf *
            (Real.exp (lamR j * S1 + (tms[j.1]).H.ubOf) -
             Real.exp (lamR j * S0 + (tms[j.1]).H.ubOf))) := by
  intro tms
  induction tms with
  | nil =>
    intro lamR acc accR _ hacc
    simpa [evalFtildeDiffTermsUb] using hacc
  | cons tm rest ih =>
    intro lamR acc accR hinfo hacc
    unfold evalFtildeDiffTermsUb
    have h0 := hinfo ⟨0, by simp⟩
    simp only [List.getElem_cons_zero] at h0
    set arg0B := B.add (B.mul tm.lam s0B) tm.H
    have harg0B : Bmem arg0B (lamR ⟨0, by simp⟩ * S0 + tm.H.ubOf) :=
      Bmem_add (Bmem_mul h0.2.2.2 hs0) (Bmem_ubOf tm.H)
    refine BUb_bsel (fun hnn => ?_) (fun _ => ?_)
    · have hge0 : 0 ≤ lamR ⟨0, by simp⟩ * S0 + tm.H.ubOf := B.nonneg_sound hnn harg0B
      have hrec := ih (fun j => lamR ⟨j.1 + 1, by simp⟩) acc accR
        (fun j => hinfo ⟨j.1 + 1, by simp⟩) hacc
      refine BUb_mono (le_of_eq ?_) hrec
      have hs := Fin.sum_univ_succ (n := rest.length) (fun j : Fin (rest.length + 1) =>
        if 0 ≤ lamR j * S0 + (tm :: rest)[j.1].H.ubOf then (0 : ℝ)
        else (tm :: rest)[j.1].c.ubOf *
          (Real.exp (lamR j * S1 + (tm :: rest)[j.1].H.ubOf) -
           Real.exp (lamR j * S0 + (tm :: rest)[j.1].H.ubOf)))
      refine congrArg (accR + ·) (hs.trans ?_)
      have h0eq : (if 0 ≤ lamR 0 * S0 + tm.H.ubOf then (0 : ℝ)
          else tm.c.ubOf * (Real.exp (lamR 0 * S1 + tm.H.ubOf) - Real.exp (lamR 0 * S0 + tm.H.ubOf))) = 0 :=
        if_pos hge0
      exact (congrArg (· + _) h0eq).trans (zero_add _)
    · set arg1B := B.add (B.mul tm.lam s1B) tm.H
      have harg1B : Bmem arg1B (lamR ⟨0, by simp⟩ * S1 + tm.H.ubOf) :=
        Bmem_add (Bmem_mul h0.2.2.2 hs1) (Bmem_ubOf tm.H)
      set diffVal := max (Real.exp (lamR ⟨0, by simp⟩ * S1 + tm.H.ubOf) -
          Real.exp (lamR ⟨0, by simp⟩ * S0 + tm.H.ubOf)) 0
      have hdiff_ge : (if 0 ≤ lamR ⟨0, by simp⟩ * S0 + tm.H.ubOf then (0 : ℝ)
          else tm.c.ubOf * (Real.exp (lamR ⟨0, by simp⟩ * S1 + tm.H.ubOf) -
            Real.exp (lamR ⟨0, by simp⟩ * S0 + tm.H.ubOf))) ≤ tm.c.ubOf * diffVal := by
        split_ifs
        · exact mul_nonneg h0.2.2.1 (le_max_right _ _)
        · exact mul_le_mul_of_nonneg_left (le_max_left _ _) h0.2.2.1
      have hdiffB := Bmem_posPartB (Bmem_sub (Bmem_exp harg1B) (Bmem_exp harg0B))
      have htermB : BUb (B.mul tm.c (posPartB (B.sub (B.exp arg1B) (B.exp arg0B)))).upperBall
          (if 0 ≤ lamR ⟨0, by simp⟩ * S0 + tm.H.ubOf then (0 : ℝ)
          else tm.c.ubOf * (Real.exp (lamR ⟨0, by simp⟩ * S1 + tm.H.ubOf) -
            Real.exp (lamR ⟨0, by simp⟩ * S0 + tm.H.ubOf))) :=
        BUb_mono hdiff_ge (BUb_upperBall (BUb_of_Bmem (Bmem_mul (Bmem_ubOf tm.c) hdiffB)))
      have hrec := ih (fun j => lamR ⟨j.1 + 1, by simp⟩)
        (B.add acc (B.mul tm.c (posPartB (B.sub (B.exp arg1B) (B.exp arg0B)))).upperBall).upperBall _
        (fun j => hinfo ⟨j.1 + 1, by simp⟩)
        (BUb_upperBall (BUb_add hacc htermB))
      refine BUb_mono (le_of_eq ?_) hrec
      have hs := Fin.sum_univ_succ (n := rest.length) (fun j : Fin (rest.length + 1) =>
        if 0 ≤ lamR j * S0 + (tm :: rest)[j.1].H.ubOf then (0 : ℝ)
        else (tm :: rest)[j.1].c.ubOf *
          (Real.exp (lamR j * S1 + (tm :: rest)[j.1].H.ubOf) -
           Real.exp (lamR j * S0 + (tm :: rest)[j.1].H.ubOf)))
      exact (congrArg (accR + ·) hs).trans (add_assoc _ _ _).symm

theorem BUb_evalFtildeSlopeUb {m : S4Model} {lamR : Fin m.terms.length → ℝ} {s0B s1B : B}
    {S0 S1 : ℝ} (hs0 : Bmem s0B S0) (hs1 : Bmem s1B S1)
    (hinfo : ∀ j : Fin m.terms.length, (m.terms[j.1]).c.ok = true ∧ (m.terms[j.1]).H.ok = true ∧
      0 ≤ (m.terms[j.1]).c.ubOf ∧ Bmem (m.terms[j.1]).lam (lamR j)) :
    let cR : Fin m.terms.length → ℝ := fun j => (m.terms[j.1]).c.ubOf
    let HR : Fin m.terms.length → ℝ := fun j => (m.terms[j.1]).H.ubOf
    BUb (evalFtildeSlopeUb m s0B s1B)
      ((F_tilde m.mBodyHi.ubOf m.iExpTot.ubOf S0 cR lamR HR S1 -
        F_tilde m.mBodyHi.ubOf m.iExpTot.ubOf S0 cR lamR HR S0) / (S1 - S0)) := by
  intro cR HR
  unfold evalFtildeSlopeUb
  cases hc : band m.ok (B.lt s0B s1B) <;> simp only [bsel]
  · exact BUb_badB _
  · have hlt : S0 < S1 := B.lt_sound (band_eq_true_iff.mp hc).2 hs0 hs1
    have hdiff_eq : F_tilde m.mBodyHi.ubOf m.iExpTot.ubOf S0 cR lamR HR S1 -
        F_tilde m.mBodyHi.ubOf m.iExpTot.ubOf S0 cR lamR HR S0 =
        m.mBodyHi.ubOf * (S1 - S0) +
          ∑ j : Fin m.terms.length,
            if 0 ≤ lamR j * S0 + HR j then (0 : ℝ)
            else cR j * (Real.exp (lamR j * S1 + HR j) - Real.exp (lamR j * S0 + HR j)) := by
      unfold F_tilde
      have hsum : (∑ j : Fin m.terms.length,
            if 0 ≤ lamR j * S0 + HR j then cR j else cR j * Real.exp (lamR j * S1 + HR j)) -
          (∑ j : Fin m.terms.length,
            if 0 ≤ lamR j * S0 + HR j then cR j else cR j * Real.exp (lamR j * S0 + HR j)) =
          ∑ j : Fin m.terms.length,
            if 0 ≤ lamR j * S0 + HR j then (0 : ℝ)
            else cR j * (Real.exp (lamR j * S1 + HR j) - Real.exp (lamR j * S0 + HR j)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      linarith [hsum]
    rw [hdiff_eq]
    have hdsB : Bmem (B.sub s1B s0B) (S1 - S0) := Bmem_sub hs1 hs0
    have hlinB := BUb_upperBall (BUb_of_Bmem (Bmem_mul (Bmem_ubOf m.mBodyHi) hdsB))
    have hnumB := BUb_evalFtildeDiffTermsUb hs0 hs1 m.terms lamR _ _ hinfo hlinB
    refine BUb_upperBall (fun hok => ?_)
    obtain ⟨hnum_ok, _⟩ := B_div_ok_parts hok
    have h1 := div_le_div_of_nonneg_right (hnumB hnum_ok) (sub_pos.mpr hlt).le
    exact h1.trans ((Bin_iff_Icc _ _).mp (Bmem_div (Bmem_ubOf _) hdsB hok)).2

end YuQ9.Cert.FourierSound
/-! upstream: YuQ9.Tails.LowBetaErf -/
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Tails.LowBetaErf`: Discretization, Panel Cover, and Tail Bounds for `erf_lin`

Helper module for `YuQ9.Tails.LowBeta` containing the definitions and proofs for:
- Matched scale `gammaSq`, `betaStar`, and all `erf_lin` error terms
  (`erfShiftPlain`, `erfShiftRefined`, `erfShiftBound`, `erfTailBound`,
   `erfPanelTerm`, `erfDiscBound`).
- Contiguous panel partition predicate `IsPanelCover` and additive integral decomposition.
- Fourier representation `T_erf_sub_erf_eq_integral` of `T_r[erf(β₀ Y)] - erf(β_{r,v} Y)`.
- High-frequency tail bound `erf_tail_norm_le`.
- Panel discretization bound `erf_disc_norm_le` (Proposition 5.6(2)(ii)).
-/

namespace YuQ9.Tails

open MeasureTheory Set Filter QStab QStab.HC
open scoped Topology

/-! ## 1. Definitions for `erf_lin` -/

/-- Matched Gaussian scale squared `γ²(β₀, r, v) = β₀² r² / (1 + 2 β₀² (1 - r²) v)`. -/
noncomputable def gammaSq (β₀ r v : ℝ) : ℝ :=
  (β₀ ^ 2 * r ^ 2) / (1 + 2 * β₀ ^ 2 * (1 - r ^ 2) * v)

/-- Geometric-mean matched `erf` scale `β_* = (γ_min² γ_max²)^{1/4}`. -/
noncomputable def betaStar (β₀ r_lo r_hi V_lo V_hi : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (gammaSq β₀ r_lo V_hi * gammaSq β₀ r_hi V_lo))

/-- Plain Frullani shift error `ln(γ_max² / γ_min²) / (2 π)`. -/
noncomputable def erfShiftPlain (β₀ r_lo r_hi V_lo V_hi : ℝ) : ℝ :=
  Real.log (gammaSq β₀ r_hi V_lo / gammaSq β₀ r_lo V_hi) / (2 * Real.pi)

/-- Refined Frullani shift error using `‖sin(w Y)‖₂ ≤ 1/√2` on `w ≤ Ω_s = π / (4 α)`. -/
noncomputable def erfShiftRefined (β₀ r_lo r_hi V_lo V_hi α : ℝ) : ℝ :=
  let g_min2 := gammaSq β₀ r_lo V_hi
  let g_max2 := gammaSq β₀ r_hi V_lo
  let Ω_s := Real.pi / (4 * α)
  let A0_om2 := Ω_s ^ 2 / (4 * g_max2)
  Real.log (g_max2 / g_min2) / (2 * Real.sqrt 2 * Real.pi) +
    (1 - 1 / Real.sqrt 2) * (Real.exp (-A0_om2) / (Real.pi * A0_om2))

/-- Shift error `E_shift = min(erfShiftPlain, erfShiftRefined)`. -/
noncomputable def erfShiftBound (β₀ r_lo r_hi V_lo V_hi α : ℝ) : ℝ :=
  min (erfShiftPlain β₀ r_lo r_hi V_lo V_hi) (erfShiftRefined β₀ r_lo r_hi V_lo V_hi α)

/-- High-frequency tail error `E_tail = (8 β₀² / (π Ω_cut²)) exp(-Ω_cut² / (4 β₀²))`. -/
noncomputable def erfTailBound (β₀ Ω_cut : ℝ) : ℝ :=
  (8 * β₀ ^ 2 / (Real.pi * Ω_cut ^ 2)) * Real.exp (-(Ω_cut ^ 2) / (4 * β₀ ^ 2))

/-- Single panel contribution to `E_disc` on `[w_a, w_b]` (Proposition 5.6(2) & `exact_q9.py`). -/
noncomputable def erfPanelTerm (β₀ ω_min V_lo V_hi α cA4_max KA KB wa wb : ℝ) : ℝ :=
  let S4_w := V_hi * α ^ 2 * wb ^ 3
  let x4 := (1 / 2) * cA4_max * S4_w * wb
  let EA := KA * V_hi * α ^ 4 * wb ^ 6
  let rad := Real.exp (-(ω_min * V_lo * wa ^ 2)) *
    (((1 / 2) * cA4_max * S4_w * Real.exp x4) ^ 2 +
     Real.exp (2 * x4 + EA) * (KA * V_hi * α ^ 4 * wb ^ 4) +
     2 * Real.exp x4 * (KB * V_hi * α ^ 4 * wb ^ 4))
  let ratio := if 0 < wa then min (2 / wa) (Real.sqrt rad) else Real.sqrt rad
  Real.exp (-(wa ^ 2) / (4 * β₀ ^ 2)) * (wb - wa) * ratio

/-- Total panel discretization error `E_disc = (2 / π) ∑_{[w_a, w_b]} erfPanelTerm ...`. -/
noncomputable def erfDiscBound (β₀ ω_min V_lo V_hi α cA4_max KA KB : ℝ)
    (panels : List (ℝ × ℝ)) : ℝ :=
  (2 / Real.pi) * (panels.map fun p => erfPanelTerm β₀ ω_min V_lo V_hi α cA4_max KA KB p.1 p.2).sum

lemma gammaSq_pos {β₀ r v : ℝ} (hβ₀ : 0 < β₀) (hr0 : 0 < r) (hr1 : r < 1) (hv : 0 ≤ v) :
    0 < gammaSq β₀ r v := by
  unfold gammaSq
  have h1mr : 0 < 1 - r ^ 2 := by nlinarith
  have hden : 0 < 1 + 2 * β₀ ^ 2 * (1 - r ^ 2) * v := by positivity
  positivity

lemma gammaSq_mono {β₀ r₁ r₂ v₁ v₂ : ℝ} (hβ₀ : 0 < β₀)
    (hr₁0 : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂1 : r₂ < 1) (hv₂0 : 0 ≤ v₂) (hv₂₁ : v₂ ≤ v₁) :
    gammaSq β₀ r₁ v₁ ≤ gammaSq β₀ r₂ v₂ := by
  unfold gammaSq
  have hv₁0 : 0 ≤ v₁ := hv₂0.trans hv₂₁
  have h1mr1 : 0 < 1 - r₁ ^ 2 := by nlinarith
  have h1mr2 : 0 < 1 - r₂ ^ 2 := by nlinarith
  have hden1 : 0 < 1 + 2 * β₀ ^ 2 * (1 - r₁ ^ 2) * v₁ := by positivity
  have hden2 : 0 < 1 + 2 * β₀ ^ 2 * (1 - r₂ ^ 2) * v₂ := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hr2 : r₁ ^ 2 ≤ r₂ ^ 2 := sq_le_sq' (by linarith) hr₁₂
  have hnum : β₀ ^ 2 * r₁ ^ 2 ≤ β₀ ^ 2 * r₂ ^ 2 := mul_le_mul_of_nonneg_left hr2 (sq_nonneg β₀)
  have hden_le : 1 + 2 * β₀ ^ 2 * (1 - r₂ ^ 2) * v₂ ≤ 1 + 2 * β₀ ^ 2 * (1 - r₁ ^ 2) * v₁ := by
    have h1 : (1 - r₂ ^ 2) * v₂ ≤ (1 - r₁ ^ 2) * v₁ := mul_le_mul (by linarith) hv₂₁ hv₂0 h1mr1.le
    nlinarith [sq_nonneg β₀]
  exact mul_le_mul hnum hden_le hden2.le (by positivity)

/-! ## 2. Elementary `L²`, Self-Adjointness, Exponential, and Panel-Cover Helpers -/

/-- Finite-cube `L²` triangle inequality: `‖f + g‖₂ ≤ ‖f‖₂ + ‖g‖₂`. -/
lemma sqrt_E_add_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : (ι → Bool) → ℝ) :
    Real.sqrt (E (fun x => (f x + g x) ^ 2)) ≤
      Real.sqrt (E (fun x => f x ^ 2)) + Real.sqrt (E (fun x => g x ^ 2)) := by
  have hf_nn : 0 ≤ E (fun x => f x ^ 2) := E_nonneg_of fun x => sq_nonneg _
  have hg_nn : 0 ≤ E (fun x => g x ^ 2) := E_nonneg_of fun x => sq_nonneg _
  have hcs := E_mul_sq_le f g
  have hfg : E (fun x => f x * g x) ≤
      Real.sqrt (E (fun x => f x ^ 2)) * Real.sqrt (E (fun x => g x ^ 2)) := by
    have hsq : E (fun x => f x * g x) ^ 2 ≤
        (Real.sqrt (E (fun x => f x ^ 2)) * Real.sqrt (E (fun x => g x ^ 2))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hf_nn, Real.sq_sqrt hg_nn]; exact hcs
    have hrhs_nn : 0 ≤ Real.sqrt (E (fun x => f x ^ 2)) * Real.sqrt (E (fun x => g x ^ 2)) := by positivity
    nlinarith
  have hexp : E (fun x => (f x + g x) ^ 2) =
      E (fun x => f x ^ 2) + 2 * E (fun x => f x * g x) + E (fun x => g x ^ 2) := by
    have hrew : (fun x => (f x + g x) ^ 2) = fun x => (f x ^ 2 + 2 * (f x * g x)) + g x ^ 2 :=
      funext fun x => by ring
    rw [hrew, E_add, E_add, E_smul]
  have hle : E (fun x => (f x + g x) ^ 2) ≤
      (Real.sqrt (E (fun x => f x ^ 2)) + Real.sqrt (E (fun x => g x ^ 2))) ^ 2 := by
    have hr : (Real.sqrt (E (fun x => f x ^ 2)) + Real.sqrt (E (fun x => g x ^ 2))) ^ 2 =
        E (fun x => f x ^ 2) + 2 * (Real.sqrt (E (fun x => f x ^ 2)) * Real.sqrt (E (fun x => g x ^ 2))) +
        E (fun x => g x ^ 2) := by
      rw [add_sq, Real.sq_sqrt hf_nn, Real.sq_sqrt hg_nn]; ring
    linarith
  calc Real.sqrt (E (fun x => (f x + g x) ^ 2))
      ≤ Real.sqrt ((Real.sqrt (E (fun x => f x ^ 2)) + Real.sqrt (E (fun x => g x ^ 2))) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = Real.sqrt (E (fun x => f x ^ 2)) + Real.sqrt (E (fun x => g x ^ 2)) :=
        Real.sqrt_sq (by positivity)

/-- Self-adjointness of the noise operator `T r`: `E[T r f · g] = E[f · T r g]`. -/
lemma E_T_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (f g : (ι → Bool) → ℝ) :
    E (fun x => T r f x * g x) = E (fun x => f x * T r g x) := by
  rw [plancherel, plancherel]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fc_T, fc_T]; ring

/-- Elementary exponential bound: `|e^x - 1| ≤ |x| e^{|x|}` for all `x : ℝ`. -/
private lemma abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx))]
    have h1 := Real.add_one_le_exp (-x)
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
    rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  · rw [abs_of_nonpos hx, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx))]
    have h1 := Real.add_one_le_exp x
    have h2 : (1 : ℝ) ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith

/-- Elementary one-sided exponential bound: if `0 ≤ K`, `x ≤ K`, and `x ≤ E_hi`,
then `e^x - 1 ≤ K * e^{E_hi}`. -/
private lemma exp_sub_one_le_of_le {x K E_hi : ℝ} (hK0 : 0 ≤ K) (hxK : x ≤ K) (hxE : x ≤ E_hi) :
    Real.exp x - 1 ≤ K * Real.exp E_hi := by
  rcases le_total x 0 with hx | hx
  · have h1 : Real.exp x - 1 ≤ 0 := sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx)
    have h2 : 0 ≤ K * Real.exp E_hi := mul_nonneg hK0 (Real.exp_pos E_hi).le
    linarith
  · have h1 := Real.add_one_le_exp (-x)
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
    rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    have hle : Real.exp x - 1 ≤ x * Real.exp x := by linarith
    have h2 : x * Real.exp x ≤ K * Real.exp E_hi :=
      mul_le_mul hxK (Real.exp_le_exp.mpr hxE) (Real.exp_pos x).le hK0
    exact hle.trans h2

/-- Contiguous panel partition predicate `IsPanelCover a b panels`:
`panels` is a finite list of adjacent intervals `[(a, w₁), (w₁, w₂), ..., (w_{k-1}, b)]`
partitioning `(a, b]`. -/
inductive IsPanelCover : ℝ → ℝ → List (ℝ × ℝ) → Prop
  | nil (a : ℝ) : IsPanelCover a a []
  | cons {a b c : ℝ} {rest : List (ℝ × ℝ)} (hab : a ≤ b) (hrest : IsPanelCover b c rest) :
      IsPanelCover a c ((a, b) :: rest)

lemma IsPanelCover.le {a b : ℝ} {panels : List (ℝ × ℝ)} (h : IsPanelCover a b panels) : a ≤ b := by
  induction h with
  | nil _ => exact le_rfl
  | cons hab _ ih => exact hab.trans ih

lemma setIntegral_Ioc_panelCover {a b : ℝ} {panels : List (ℝ × ℝ)} {f : ℝ → ℝ}
    (hcov : IsPanelCover a b panels) (hf : IntegrableOn f (Ioc a b) volume) :
    ∫ w in Ioc a b, f w = (panels.map fun p => ∫ w in Ioc p.1 p.2, f w).sum := by
  induction hcov with
  | nil c => simp
  | @cons x y z rest hxy hrest ih =>
    have hyz : y ≤ z := hrest.le
    have hsplit : Ioc x z = Ioc x y ∪ Ioc y z := (Set.Ioc_union_Ioc_eq_Ioc hxy hyz).symm
    have hdisj : Disjoint (Ioc x y) (Ioc y z) := Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hf1 : IntegrableOn f (Ioc x y) volume := hf.mono_set (Set.Ioc_subset_Ioc_right hyz)
    have hf2 : IntegrableOn f (Ioc y z) volume := hf.mono_set (Set.Ioc_subset_Ioc_left hxy)
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hf1 hf2, ih hf2]
    simp

/-! ## 3. Fourier Representation and Integrability of `T_r[erf(β₀ Y)] - erf(β_{r,v} Y)` -/

/-- Integrability of `(sin(w y) / w) * exp(-A w²)` on `(0, ∞)` for `A > 0`. -/
lemma integrableOn_sin_div_mul_exp {A : ℝ} (hA : 0 < A) (y : ℝ) :
    IntegrableOn (fun w : ℝ => (Real.sin (w * y) / w) * Real.exp (-A * w ^ 2)) (Ioi (0 : ℝ)) volume := by
  refine ((integrable_exp_neg_mul_sq hA).const_mul |y|).integrableOn.mono'
    (ContinuousOn.aestronglyMeasurable (fun w hw =>
      (((Continuous.continuousAt (by fun_prop)).div continuousAt_id (ne_of_gt hw)).mul
        (Continuous.continuousAt (by fun_prop))).continuousWithinAt) measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w hw => ?_))
  have hw0 : 0 < w := hw
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hw0]
  have hsin : |Real.sin (w * y)| ≤ w * |y| := by
    calc |Real.sin (w * y)| ≤ |w * y| := Real.abs_sin_le_abs
      _ = w * |y| := by rw [abs_mul, abs_of_pos hw0]
  have hdiv : |Real.sin (w * y)| / w ≤ |y| := (div_le_iff₀ hw0).mpr (by linarith)
  exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le

/-- Integrability on `(0, ∞)` of the discretization integrand `G(w, x)`. -/
lemma integrableOn_erf_diff_integrand {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {β₀ r : ℝ} (hβ₀ : 0 < β₀) (hr0 : 0 < r) (hr1 : r < 1) (x : ι → Bool) :
    let Y := radSum a
    let v := pow_sum a 2
    let ω := 1 - r ^ 2
    IntegrableOn (fun w : ℝ =>
      (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
        (T r (fun y => Real.sin (w * Y y)) x - Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)))
      (Ioi (0 : ℝ)) volume := by
  intro Y v ω
  have hA0 : 0 < 1 / (4 * β₀ ^ 2) := by positivity
  have hint_A : IntegrableOn (fun w : ℝ => (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
      T r (fun y => Real.sin (w * Y y)) x) (Ioi (0 : ℝ)) volume := by
    unfold T
    have hrew : (fun w : ℝ => (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
        ∑ y : ι → Bool, (∏ i, kfac r (x i) (y i)) * Real.sin (w * Y y)) =
        fun w => ∑ y : ι → Bool, ((∏ i, kfac r (x i) (y i)) * (2 / Real.pi)) *
          ((Real.sin (w * Y y) / w) * Real.exp (-(1 / (4 * β₀ ^ 2)) * w ^ 2)) := by
      funext w; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have harg : -(1 / (4 * β₀ ^ 2)) * w ^ 2 = -(w ^ 2) / (4 * β₀ ^ 2) := by ring
      rw [harg]; ring
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun y _ => (integrableOn_sin_div_mul_exp hA0 (Y y)).const_mul _
  have hint_B : IntegrableOn (fun w : ℝ => (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
      (Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x))) (Ioi (0 : ℝ)) volume := by
    have hA_comb : 0 < 1 / (4 * β₀ ^ 2) + ω * v / 2 := by
      have hω : 0 < ω := by dsimp [ω]; nlinarith
      have hv : 0 ≤ v := pow_sum_two_nonneg a
      positivity
    refine IntegrableOn.congr_fun ((integrableOn_sin_div_mul_exp hA_comb (r * Y x)).const_mul (2 / Real.pi))
      (fun w _ => ?_) measurableSet_Ioi
    have harg : -(1 / (4 * β₀ ^ 2) + ω * v / 2) * w ^ 2 =
        -(w ^ 2) / (4 * β₀ ^ 2) + -(ω * v * w ^ 2 / 2) := by ring
    rw [harg, Real.exp_add, show w * (r * Y x) = r * w * Y x by ring]; ring
  exact IntegrableOn.congr_fun (hint_A.sub hint_B) (fun w _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi

/-- Exact Fourier integral representation of `T_r[erf(β₀ Y)] - erf(β_{r,v} Y)`. -/
lemma T_erf_sub_erf_eq_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {β₀ r : ℝ} (hβ₀ : 0 < β₀) (hr0 : 0 < r) (hr1 : r < 1) (x : ι → Bool) :
    let Y := radSum a
    let v := pow_sum a 2
    let ω := 1 - r ^ 2
    let β_rv := Real.sqrt (gammaSq β₀ r v)
    T r (fun y => erf (β₀ * Y y)) x - erf (β_rv * Y x) =
      ∫ w in Ioi (0 : ℝ), (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
        (T r (fun y => Real.sin (w * Y y)) x - Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) := by
  intro Y v ω β_rv
  have hv_nn : 0 ≤ v := pow_sum_two_nonneg a
  have hgrv : 0 < gammaSq β₀ r v := gammaSq_pos hβ₀ hr0 hr1 hv_nn
  have hβrv : 0 < β_rv := Real.sqrt_pos.mpr hgrv
  have hA0 : 0 < 1 / (4 * β₀ ^ 2) := by positivity
  -- Part A: Move `T r` inside the Fourier integral of `erf(β₀ Y)`.
  have hT_int : T r (fun y => erf (β₀ * Y y)) x =
      ∫ w in Ioi (0 : ℝ), (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
        T r (fun y => Real.sin (w * Y y)) x := by
    unfold T
    have hterm : ∀ y : ι → Bool,
        (∏ i, kfac r (x i) (y i)) * erf (β₀ * Y y) =
          ∫ w in Ioi (0 : ℝ), (∏ i, kfac r (x i) (y i)) *
            ((2 / Real.pi) * (Real.sin (w * Y y) / w) * Real.exp (-(w ^ 2) / (4 * β₀ ^ 2))) := fun y => by
      rw [erf_eq_fourier_integral hβ₀, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun w _ => by ring
    simp_rw [hterm]
    have hint_y : ∀ y : ι → Bool,
        IntegrableOn (fun w : ℝ => (∏ i, kfac r (x i) (y i)) *
          ((2 / Real.pi) * (Real.sin (w * Y y) / w) * Real.exp (-(w ^ 2) / (4 * β₀ ^ 2))))
          (Ioi (0 : ℝ)) volume := fun y => by
      refine IntegrableOn.congr_fun
        ((integrableOn_sin_div_mul_exp hA0 (Y y)).const_mul ((∏ i, kfac r (x i) (y i)) * (2 / Real.pi)))
        (fun w _ => ?_) measurableSet_Ioi
      have harg : -(1 / (4 * β₀ ^ 2)) * w ^ 2 = -(w ^ 2) / (4 * β₀ ^ 2) := by ring
      rw [harg]; ring
    rw [← integral_finsetSum Finset.univ fun y _ => hint_y y]
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  -- Part B: Change of variable `u = r * w` in the Fourier integral of `erf(β_{r,v} Y)`.
  have herf_rv : erf (β_rv * Y x) =
      ∫ w in Ioi (0 : ℝ), (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
        (Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) := by
    rw [erf_eq_fourier_integral hβrv]
    have hcov := integral_comp_mul_left_Ioi'
      (fun u : ℝ => (Real.sin (u * Y x) / u) * Real.exp (-(u ^ 2) / (4 * β_rv ^ 2))) 0 hr0
    rw [mul_zero] at hcov
    rw [← hcov, smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    have hw0 : 0 < w := hw
    have hexp_arg : -((r * w) ^ 2) / (4 * β_rv ^ 2) = -(w ^ 2) / (4 * β₀ ^ 2) + -(ω * v * w ^ 2 / 2) := by
      have hsq : β_rv ^ 2 = gammaSq β₀ r v := Real.sq_sqrt hgrv.le
      rw [hsq]; unfold gammaSq; dsimp [ω]
      have hden : 1 + 2 * β₀ ^ 2 * (1 - r ^ 2) * v ≠ 0 := by
        have : 0 < 1 - r ^ 2 := by nlinarith
        positivity
      field_simp [hβ₀.ne', hr0.ne', hden]; ring
    rw [hexp_arg, Real.exp_add]
    field_simp [hr0.ne', hw0.ne']
  -- Combine via `integral_sub`.
  have hint_A : IntegrableOn (fun w : ℝ => (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
      T r (fun y => Real.sin (w * Y y)) x) (Ioi (0 : ℝ)) volume := by
    unfold T
    have hrew : (fun w : ℝ => (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
        ∑ y : ι → Bool, (∏ i, kfac r (x i) (y i)) * Real.sin (w * Y y)) =
        fun w => ∑ y : ι → Bool, ((∏ i, kfac r (x i) (y i)) * (2 / Real.pi)) *
          ((Real.sin (w * Y y) / w) * Real.exp (-(1 / (4 * β₀ ^ 2)) * w ^ 2)) := by
      funext w; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have harg : -(1 / (4 * β₀ ^ 2)) * w ^ 2 = -(w ^ 2) / (4 * β₀ ^ 2) := by ring
      rw [harg]; ring
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun y _ => (integrableOn_sin_div_mul_exp hA0 (Y y)).const_mul _
  have hint_B : IntegrableOn (fun w : ℝ => (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
      (Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x))) (Ioi (0 : ℝ)) volume := by
    have hA_comb : 0 < 1 / (4 * β₀ ^ 2) + ω * v / 2 := by
      have : 0 < ω := by dsimp [ω]; nlinarith
      positivity
    refine IntegrableOn.congr_fun ((integrableOn_sin_div_mul_exp hA_comb (r * Y x)).const_mul (2 / Real.pi))
      (fun w _ => ?_) measurableSet_Ioi
    have harg' : -(1 / (4 * β₀ ^ 2) + ω * v / 2) * w ^ 2 =
        -(w ^ 2) / (4 * β₀ ^ 2) + -(ω * v * w ^ 2 / 2) := by ring
    rw [harg', Real.exp_add, show w * (r * Y x) = r * w * Y x by ring]; ring
  rw [hT_int, herf_rv, ← integral_sub hint_A hint_B]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ => by ring

/-- Pointwise bound `|T_r[sin(w Y)](x) - e^{-ω v w² / 2} sin(r w Y x)| ≤ 2`. -/
private lemma abs_D_sin_le_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (w : ℝ) (x : ι → Bool) :
    |T r (fun y => Real.sin (w * radSum a y)) x -
      Real.exp (-((1 - r ^ 2) * pow_sum a 2 * w ^ 2 / 2)) * Real.sin (r * w * radSum a x)| ≤ 2 := by
  have h1 : |T r (fun y => Real.sin (w * radSum a y)) x| ≤ 1 :=
    abs_T_le_one (by rw [abs_of_pos hr0]; exact hr1.le) (fun y => Real.abs_sin_le_one _) x
  have h2 : |Real.exp (-((1 - r ^ 2) * pow_sum a 2 * w ^ 2 / 2)) * Real.sin (r * w * radSum a x)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-((1 - r ^ 2) * pow_sum a 2 * w ^ 2 / 2)) ≤ 1 := by
      have hω : 0 < 1 - r ^ 2 := by nlinarith
      have hv : 0 ≤ pow_sum a 2 := pow_sum_two_nonneg a
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    exact mul_le_one₀ hexp (abs_nonneg _) (Real.abs_sin_le_one _)
  calc |T r (fun y => Real.sin (w * radSum a y)) x -
        Real.exp (-((1 - r ^ 2) * pow_sum a 2 * w ^ 2 / 2)) * Real.sin (r * w * radSum a x)|
      ≤ |T r (fun y => Real.sin (w * radSum a y)) x| +
        |Real.exp (-((1 - r ^ 2) * pow_sum a 2 * w ^ 2 / 2)) * Real.sin (r * w * radSum a x)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

/-- Helper: continuity of `w ↦ √(E[G(w)²])` on any set disjoint from `{0}`. -/
private lemma continuousOn_erf_diff_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (β₀ r : ℝ) {S : Set ℝ} (hS : ∀ w ∈ S, w ≠ 0) :
    let Y := radSum a
    let v := pow_sum a 2
    let ω := 1 - r ^ 2
    let G : ℝ → (ι → Bool) → ℝ := fun w x =>
      (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
        (T r (fun y => Real.sin (w * Y y)) x - Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x))
    ContinuousOn (fun w => Real.sqrt (E (fun x => G w x ^ 2))) S := by
  intro Y v ω G
  have hcont_D : ∀ x : ι → Bool, Continuous (fun w : ℝ =>
      T r (fun y => Real.sin (w * Y y)) x - Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) := by
    intro x; unfold T; fun_prop
  have hcont_G : ∀ x : ι → Bool, ContinuousOn (fun w => G w x ^ 2) S := fun x w hw =>
    ((((continuousAt_const.mul ((Continuous.continuousAt (by fun_prop)).div continuousAt_id (hS w hw))).mul
      (hcont_D x).continuousAt).pow 2).continuousWithinAt)
  have hcont_E : ContinuousOn (fun w => E (fun x => G w x ^ 2)) S := by
    unfold E
    exact (continuousOn_finsetSum Finset.univ fun x _ => hcont_G x).div_const _
  exact Real.continuous_sqrt.comp_continuousOn hcont_E

/-! ## 4. High-Frequency Tail Bound `E_tail` -/

/-- **High-Frequency Tail Bound `E_tail` (Proposition 5.6(2)(ii)):**
`‖∫_{w > Ω_cut} (2/π) (e^{-w²/(4 β₀²)} / w) D_sin(w) dw‖₂ ≤ erfTailBound β₀ Ω_cut`. -/
theorem erf_tail_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {β₀ r Ω_cut : ℝ} (hβ₀ : 0 < β₀) (hr0 : 0 < r) (hr1 : r < 1) (hΩ : 0 < Ω_cut) :
    let Y := radSum a
    let v := pow_sum a 2
    let ω := 1 - r ^ 2
    let G : ℝ → (ι → Bool) → ℝ := fun w x =>
      (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
        (T r (fun y => Real.sin (w * Y y)) x - Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x))
    Real.sqrt (E (fun x => (∫ w in Ioi Ω_cut, G w x) ^ 2)) ≤ erfTailBound β₀ Ω_cut := by
  intro Y v ω G
  set A : ℝ := 1 / (4 * β₀ ^ 2)
  have hA : 0 < A := by positivity
  have htail_base : IntegrableOn (fun w : ℝ => Real.exp (-A * w ^ 2) / w) (Ioi Ω_cut) volume := by
    refine ((integrable_exp_neg_mul_sq hA).const_mul (1 / Ω_cut)).integrableOn.mono'
      (ContinuousOn.aestronglyMeasurable (fun w hw =>
        ((Continuous.continuousAt (by fun_prop)).div continuousAt_id
          (ne_of_gt (lt_trans hΩ hw))).continuousWithinAt) measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w hw => ?_))
    have hw_pos : 0 < w := lt_trans hΩ hw
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hw_pos), one_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hΩ hw.out.le) (Real.exp_pos _).le
  have hG_abs : ∀ w : ℝ, Ω_cut < w → ∀ x : ι → Bool,
      |G w x| ≤ (4 / Real.pi) * (Real.exp (-A * w ^ 2) / w) := by
    intro w hw x
    have hw_pos : 0 < w := lt_trans hΩ hw
    dsimp [G]
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi), abs_div,
      abs_of_pos (Real.exp_pos _), abs_of_pos hw_pos]
    have h2 := abs_D_sin_le_two a hr0 hr1 w x
    have harg : -(w ^ 2) / (4 * β₀ ^ 2) = -A * w ^ 2 := by dsimp [A]; ring
    rw [harg]
    calc (2 / Real.pi) * (Real.exp (-A * w ^ 2) / w) *
          |T r (fun y => Real.sin (w * Y y)) x - Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)|
        ≤ (2 / Real.pi) * (Real.exp (-A * w ^ 2) / w) * 2 := by gcongr
      _ = (4 / Real.pi) * (Real.exp (-A * w ^ 2) / w) := by ring
  have hG_int : ∀ x : ι → Bool, IntegrableOn (fun w => G w x) (Ioi Ω_cut) volume := fun x =>
    (integrableOn_erf_diff_integrand a hβ₀ hr0 hr1 x).mono_set (Set.Ioi_subset_Ioi hΩ.le)
  have hnorm_le : ∀ w : ℝ, Ω_cut < w →
      Real.sqrt (E (fun x => G w x ^ 2)) ≤ (4 / Real.pi) * (Real.exp (-A * w ^ 2) / w) := by
    intro w hw
    have hw_pos : 0 < w := lt_trans hΩ hw
    have hE_le : E (fun x => G w x ^ 2) ≤ ((4 / Real.pi) * (Real.exp (-A * w ^ 2) / w)) ^ 2 := by
      calc E (fun x => G w x ^ 2) ≤ E (fun _ : ι → Bool => ((4 / Real.pi) * (Real.exp (-A * w ^ 2) / w)) ^ 2) := by
            refine E_mono fun x => ?_
            rw [← sq_abs (G w x)]
            exact sq_le_sq' (by linarith [abs_nonneg (G w x), hG_abs w hw x]) (hG_abs w hw x)
        _ = ((4 / Real.pi) * (Real.exp (-A * w ^ 2) / w)) ^ 2 := E_const _
    calc Real.sqrt (E (fun x => G w x ^ 2))
        ≤ Real.sqrt (((4 / Real.pi) * (Real.exp (-A * w ^ 2) / w)) ^ 2) := Real.sqrt_le_sqrt hE_le
      _ = (4 / Real.pi) * (Real.exp (-A * w ^ 2) / w) := Real.sqrt_sq (by positivity)
  have hcont_N : ContinuousOn (fun w => Real.sqrt (E (fun x => G w x ^ 2))) (Ioi Ω_cut) :=
    continuousOn_erf_diff_norm a β₀ r fun w hw => ne_of_gt (lt_trans hΩ hw)
  have hN_int : IntegrableOn (fun w => Real.sqrt (E (fun x => G w x ^ 2))) (Ioi Ω_cut) volume :=
    (htail_base.const_mul (4 / Real.pi)).mono' (hcont_N.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w hw => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hnorm_le w hw))
  calc Real.sqrt (E (fun x => (∫ w in Ioi Ω_cut, G w x) ^ 2))
      ≤ ∫ w in Ioi Ω_cut, Real.sqrt (E (fun x => G w x ^ 2)) := sqrt_E_integral_sq_le hG_int hN_int
    _ ≤ ∫ w in Ioi Ω_cut, (4 / Real.pi) * (Real.exp (-A * w ^ 2) / w) :=
        setIntegral_mono_on hN_int (htail_base.const_mul (4 / Real.pi)) measurableSet_Ioi hnorm_le
    _ = (4 / Real.pi) * ∫ w in Ioi Ω_cut, Real.exp (-A * w ^ 2) / w := integral_const_mul _ _
    _ ≤ (4 / Real.pi) * (Real.exp (-A * Ω_cut ^ 2) / (2 * A * Ω_cut ^ 2)) :=
        mul_le_mul_of_nonneg_left (integral_Ioi_exp_neg_div_w_le hA hΩ) (by positivity)
    _ = erfTailBound β₀ Ω_cut := by
        unfold erfTailBound; dsimp [A]
        have harg : -(1 / (4 * β₀ ^ 2)) * Ω_cut ^ 2 = -(Ω_cut ^ 2) / (4 * β₀ ^ 2) := by ring
        rw [harg]; field_simp [Real.pi_pos.ne', hβ₀.ne', hΩ.ne']; ring

/-! ## 5. Panel Discretization Bound `E_disc` -/

set_option maxHeartbeats 600000 in
/-- Pointwise panel frequency bound on `√(E[(D_sin(w) / w)²])` for `w ∈ (wa, wb]`. -/
private lemma D_sin_norm_div_w_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {r r_hi V_lo V_hi α u₁ cA4_max KA KB wa wb w : ℝ}
    (hr0 : 0 < r) (hrhi : r ≤ r_hi) (hrhi1 : r_hi < 1)
    (hVlo0 : 0 ≤ V_lo) (hVlo : V_lo ≤ pow_sum a 2) (hVhi : pow_sum a 2 ≤ V_hi)
    (hα : 0 < α) (ha_le : ∀ j, |a j| ≤ α)
    (hu₁_cond : 0 < 1 - u₁ ^ 2 / 3)
    (ha46 : 30 * (1 + 3 * r ^ 2) ≥ (1 + 10 * r ^ 2 + 5 * r ^ 4) * u₁ ^ 2)
    (hy_lt1 : ((1 - r ^ 2) / 2) * u₁ ^ 2 < 1)
    (hcA4 : |(1 - r ^ 2) * (3 * r ^ 2 - 1) / 6| ≤ cA4_max)
    (hKA0 : 0 ≤ KA)
    (hKA : (1 - r ^ 2) * (u₁ ^ 2 / 315 - 2 / 45) + (1 - r ^ 2) ^ 2 / 3 -
        (1 - r ^ 2) ^ 3 / 3 * (1 - u₁ ^ 2 / 3) ^ 3 ≤ KA)
    (hKB0 : 0 ≤ KB)
    (hKB : let ω := 1 - r ^ 2; let a2 := ω / 2; let a4 := ω * (1 + 3 * r ^ 2) / 24
        let a6 := ω * (1 + 10 * r ^ 2 + 5 * r ^ 4) / 720
        a6 - a2 * a4 + (a4 ^ 2 + 2 * a2 * a6) / 2 * u₁ ^ 2 + a6 ^ 2 / 2 * u₁ ^ 6 +
          a2 ^ 3 / (3 * (1 - a2 * u₁ ^ 2)) ≤ KB)
    (hwa0 : 0 ≤ wa) (hw_lo : wa < w) (hw_hi : w ≤ wb) (hwb_cut : wb ≤ u₁ / α) :
    let Y := radSum a
    let v := pow_sum a 2
    let ω := 1 - r ^ 2
    let ω_min := 1 - r_hi ^ 2
    let S4_w := V_hi * α ^ 2 * wb ^ 3
    let x4 := (1 / 2) * cA4_max * S4_w * wb
    let EA := KA * V_hi * α ^ 4 * wb ^ 6
    let rad := Real.exp (-(ω_min * V_lo * wa ^ 2)) *
      (((1 / 2) * cA4_max * S4_w * Real.exp x4) ^ 2 +
       Real.exp (2 * x4 + EA) * (KA * V_hi * α ^ 4 * wb ^ 4) +
       2 * Real.exp x4 * (KB * V_hi * α ^ 4 * wb ^ 4))
    Real.sqrt (E (fun x => ((T r (fun y => Real.sin (w * Y y)) x -
      Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) / w) ^ 2)) ≤
      if 0 < wa then min (2 / wa) (Real.sqrt rad) else Real.sqrt rad := by
  intro Y v ω ω_min S4_w x4 EA rad
  have hr1 : r < 1 := lt_of_le_of_lt hrhi hrhi1
  have hw_pos : 0 < w := lt_of_le_of_lt hwa0 hw_lo
  have hwb_pos : 0 < wb := lt_of_lt_of_le hw_pos hw_hi
  have hv_nn : 0 ≤ v := pow_sum_two_nonneg a
  have hVhi_nn : 0 ≤ V_hi := hv_nn.trans hVhi
  have hω_pos : 0 < ω := by dsimp [ω]; nlinarith
  have hωmin_nn : 0 ≤ ω_min := by dsimp [ω_min]; nlinarith
  have hωmin_le : ω_min ≤ ω := by dsimp [ω_min, ω]; nlinarith
  have hcA4_nn : 0 ≤ cA4_max := (abs_nonneg _).trans hcA4
  -- Main bound `≤ √rad`.
  have hrad_bd :
      Real.sqrt (E (fun x => ((T r (fun y => Real.sin (w * Y y)) x -
        Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) / w) ^ 2)) ≤ Real.sqrt rad := by
    apply Real.sqrt_le_sqrt
    have hdiv_out : E (fun x => ((T r (fun y => Real.sin (w * Y y)) x -
        Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) / w) ^ 2) =
        E (fun x => (T r (fun y => Real.sin (w * Y y)) x -
          Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) ^ 2) / w ^ 2 := by
      have hrew : (fun x => ((T r (fun y => Real.sin (w * Y y)) x -
          Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) / w) ^ 2) =
          fun x => (1 / w ^ 2) * (T r (fun y => Real.sin (w * Y y)) x -
            Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) ^ 2 :=
        funext fun x => by ring
      rw [hrew, E_smul]; ring
    rw [hdiv_out, div_le_iff₀ (sq_pos_of_pos hw_pos)]
    refine (E_T_sin_sub_sq_le a r w).trans ?_
    let u : ι → ℝ := fun j => w * |a j|
    have hu_nn : ∀ j, 0 ≤ u j := fun j => by dsimp [u]; positivity
    have hu_le : ∀ j, u j ≤ u₁ := fun j => by
      dsimp [u]
      calc w * |a j| ≤ wb * α := mul_le_mul hw_hi (ha_le j) (abs_nonneg _) hwb_pos.le
        _ ≤ (u₁ / α) * α := mul_le_mul_of_nonneg_right hwb_cut hα.le
        _ = u₁ := div_mul_cancel₀ u₁ hα.ne'
    have hA_even : ∀ j, 1 - ω * Real.sin (w * a j) ^ 2 = 1 - ω * Real.sin (u j) ^ 2 := fun j => by
      dsimp [u]
      rcases le_total 0 (a j) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, mul_neg, Real.sin_neg, neg_sq]
    have hB_even : ∀ j, Real.cos (w * a j) * Real.cos (r * w * a j) +
          r * Real.sin (w * a j) * Real.sin (r * w * a j) =
        Real.cos (u j) * Real.cos (r * u j) + r * Real.sin (u j) * Real.sin (r * u j) := fun j => by
      dsimp [u]
      rcases le_total 0 (a j) with h | h
      · rw [abs_of_nonneg h, mul_assoc]
      · rw [abs_of_nonpos h]
        have h1 : w * -a j = -(w * a j) := by ring
        rw [h1]
        have h2 : r * -(w * a j) = -(r * w * a j) := by ring
        rw [h2, Real.cos_neg, Real.cos_neg, Real.sin_neg, Real.sin_neg]; ring
    have hrewA : ∏ j : ι, (1 - (1 - r ^ 2) * Real.sin (w * a j) ^ 2) =
        ∏ j : ι, (1 - ω * Real.sin (u j) ^ 2) := Finset.prod_congr rfl fun j _ => hA_even j
    have hrewB : ∏ j : ι, (Real.cos (w * a j) * Real.cos (r * w * a j) +
          r * Real.sin (w * a j) * Real.sin (r * w * a j)) =
        ∏ j : ι, (Real.cos (u j) * Real.cos (r * u j) + r * Real.sin (u j) * Real.sin (r * u j)) :=
      Finset.prod_congr rfl fun j _ => hB_even j
    rw [hrewA, hrewB]
    set cA4 : ℝ := ω * (3 * r ^ 2 - 1) / 6
    set cB4 : ℝ := ω * (3 * r ^ 2 - 1) / 12
    have hremA : ∀ j, 0 < 1 - ω * Real.sin (u j) ^ 2 ∧
        Real.log (1 - ω * Real.sin (u j) ^ 2) + ω * u j ^ 2 - cA4 * u j ^ 4 ≤ KA * u j ^ 6 := fun j => by
      obtain ⟨hpos, hle⟩ := remainder_A_le hr0 hr1 (hu_nn j) (hu_le j) hu₁_cond
      exact ⟨hpos, hle.trans (mul_le_mul_of_nonneg_right hKA (pow_nonneg (hu_nn j) 6))⟩
    have hremB : ∀ j, 0 < Real.cos (u j) * Real.cos (r * u j) + r * Real.sin (u j) * Real.sin (r * u j) ∧
        -Real.log (Real.cos (u j) * Real.cos (r * u j) + r * Real.sin (u j) * Real.sin (r * u j)) -
          (ω / 2) * u j ^ 2 + cB4 * u j ^ 4 ≤ KB * u j ^ 6 := fun j => by
      obtain ⟨hpos, hle⟩ := neg_remainder_B_le hr0 hr1 (hu_nn j) (hu_le j) ha46 hy_lt1
      exact ⟨hpos, hle.trans (mul_le_mul_of_nonneg_right hKB (pow_nonneg (hu_nn j) 6))⟩
    set S4 : ℝ := ∑ j : ι, u j ^ 4
    set S6 : ℝ := ∑ j : ι, u j ^ 6
    set X : ℝ := (cA4 / 2) * S4
    set RA : ℝ := ∑ j : ι, (Real.log (1 - ω * Real.sin (u j) ^ 2) + ω * u j ^ 2 - cA4 * u j ^ 4)
    set RB : ℝ := ∑ j : ι, (Real.log (Real.cos (u j) * Real.cos (r * u j) +
      r * Real.sin (u j) * Real.sin (r * u j)) + (ω / 2) * u j ^ 2 - cB4 * u j ^ 4)
    have hS2 : ∑ j : ι, u j ^ 2 = v * w ^ 2 := by
      unfold v pow_sum; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by dsimp [u]; rw [mul_pow, sq_abs]; ring
    have hS4_nn : 0 ≤ S4 := Finset.sum_nonneg fun j _ => pow_nonneg (hu_nn j) 4
    have hS6_nn : 0 ≤ S6 := Finset.sum_nonneg fun j _ => pow_nonneg (hu_nn j) 6
    have hS4_le : S4 ≤ V_hi * α ^ 2 * w ^ 4 := by
      calc S4 = ∑ j : ι, w ^ 4 * (a j ^ 2 * a j ^ 2) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp [u]; rw [mul_pow, show |a j| ^ 4 = (|a j| ^ 2) ^ 2 by ring, sq_abs]; ring
        _ ≤ ∑ j : ι, w ^ 4 * (α ^ 2 * a j ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hj : a j ^ 2 ≤ α ^ 2 := by
              rw [← sq_abs (a j)]; exact sq_le_sq' (by linarith [abs_nonneg (a j), ha_le j]) (ha_le j)
            gcongr
        _ = v * α ^ 2 * w ^ 4 := by
            unfold v pow_sum; rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
        _ ≤ V_hi * α ^ 2 * w ^ 4 := by gcongr
    have hS6_le : S6 ≤ V_hi * α ^ 4 * w ^ 6 := by
      calc S6 = ∑ j : ι, w ^ 6 * (a j ^ 4 * a j ^ 2) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp [u]; rw [mul_pow, show |a j| ^ 6 = (|a j| ^ 2) ^ 3 by ring, sq_abs]; ring
        _ ≤ ∑ j : ι, w ^ 6 * (α ^ 4 * a j ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hj : a j ^ 4 ≤ α ^ 4 := by
              have hj2 : a j ^ 2 ≤ α ^ 2 := by
                rw [← sq_abs (a j)]; exact sq_le_sq' (by linarith [abs_nonneg (a j), ha_le j]) (ha_le j)
              have h4 : a j ^ 4 = (a j ^ 2) ^ 2 := by ring
              have h4' : α ^ 4 = (α ^ 2) ^ 2 := by ring
              rw [h4, h4']; exact pow_le_pow_left₀ (sq_nonneg _) hj2 2
            gcongr
        _ = v * α ^ 4 * w ^ 6 := by
            unfold v pow_sum; rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
        _ ≤ V_hi * α ^ 4 * w ^ 6 := by gcongr
    have hprodA : ∏ j : ι, (1 - ω * Real.sin (u j) ^ 2) =
        Real.exp (-(ω * v * w ^ 2)) * Real.exp (2 * X) * Real.exp RA := by
      have h1 : ∏ j : ι, (1 - ω * Real.sin (u j) ^ 2) =
          Real.exp (∑ j : ι, Real.log (1 - ω * Real.sin (u j) ^ 2)) := by
        rw [Real.exp_sum]
        exact Finset.prod_congr rfl fun j _ => (Real.exp_log (hremA j).1).symm
      rw [h1, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have hsum : RA = (∑ j : ι, Real.log (1 - ω * Real.sin (u j) ^ 2)) + ω * (v * w ^ 2) - cA4 * S4 := by
        dsimp [RA, S4]; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hS2]
      dsimp [X]; linarith
    have hprodB : ∏ j : ι, (Real.cos (u j) * Real.cos (r * u j) + r * Real.sin (u j) * Real.sin (r * u j)) =
        Real.exp (-(ω * v * w ^ 2 / 2)) * Real.exp X * Real.exp RB := by
      have h1 : ∏ j : ι, (Real.cos (u j) * Real.cos (r * u j) + r * Real.sin (u j) * Real.sin (r * u j)) =
          Real.exp (∑ j : ι, Real.log (Real.cos (u j) * Real.cos (r * u j) +
            r * Real.sin (u j) * Real.sin (r * u j))) := by
        rw [Real.exp_sum]
        exact Finset.prod_congr rfl fun j _ => (Real.exp_log (hremB j).1).symm
      rw [h1, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have hsum : RB = (∑ j : ι, Real.log (Real.cos (u j) * Real.cos (r * u j) +
            r * Real.sin (u j) * Real.sin (r * u j))) + (ω / 2) * (v * w ^ 2) - cB4 * S4 := by
        dsimp [RB, S4]; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hS2]
      have hcb : cB4 = cA4 / 2 := by dsimp [cA4, cB4]; ring
      dsimp [X]; rw [hcb] at hsum; linarith
    have hid : (∏ j : ι, (1 - ω * Real.sin (u j) ^ 2)) -
        2 * Real.exp (-(ω * v * w ^ 2 / 2)) *
          (∏ j : ι, (Real.cos (u j) * Real.cos (r * u j) + r * Real.sin (u j) * Real.sin (r * u j))) +
        Real.exp (-(ω * v * w ^ 2)) =
        Real.exp (-(ω * v * w ^ 2)) *
          ((Real.exp X - 1) ^ 2 + Real.exp (2 * X) * (Real.exp RA - 1) +
            2 * Real.exp X * (1 - Real.exp RB)) := by
      rw [hprodA, hprodB]
      have he2 : Real.exp (-(ω * v * w ^ 2 / 2)) * Real.exp (-(ω * v * w ^ 2 / 2)) =
          Real.exp (-(ω * v * w ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
      have heX2 : Real.exp (2 * X) = Real.exp X ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
      rw [heX2, ← he2]; ring
    rw [hid]
    have hX_abs : |X| ≤ (1 / 2) * cA4_max * V_hi * α ^ 2 * w ^ 4 := by
      dsimp [X]; rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hS4_nn]
      have h1 : |cA4| / 2 * S4 ≤ cA4_max / 2 * (V_hi * α ^ 2 * w ^ 4) :=
        mul_le_mul (div_le_div_of_nonneg_right hcA4 (by norm_num)) hS4_le hS4_nn (by positivity)
      linarith
    have hX_le_x4 : |X| ≤ x4 := by
      dsimp [x4, S4_w]
      have hw4 : w ^ 4 ≤ wb ^ 4 := pow_le_pow_left₀ hw_pos.le hw_hi 4
      calc |X| ≤ (1 / 2) * cA4_max * V_hi * α ^ 2 * w ^ 4 := hX_abs
        _ ≤ (1 / 2) * cA4_max * V_hi * α ^ 2 * wb ^ 4 := by gcongr
        _ = (1 / 2) * cA4_max * (V_hi * α ^ 2 * wb ^ 3) * wb := by ring
    have hRA_le : RA ≤ KA * S6 := by
      dsimp [RA, S6]; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => (hremA j).2
    have hRA_le_EA : RA ≤ EA := by
      dsimp [EA]
      have hw6 : w ^ 6 ≤ wb ^ 6 := pow_le_pow_left₀ hw_pos.le hw_hi 6
      calc RA ≤ KA * S6 := hRA_le
        _ ≤ KA * (V_hi * α ^ 4 * w ^ 6) := mul_le_mul_of_nonneg_left hS6_le hKA0
        _ ≤ KA * (V_hi * α ^ 4 * wb ^ 6) := by gcongr
        _ = KA * V_hi * α ^ 4 * wb ^ 6 := by ring
    have hnegRB_le : -RB ≤ KB * S6 := by
      dsimp [RB, S6]; rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hj := (hremB j).2; linarith
    have he0_le : Real.exp (-(ω * v * w ^ 2)) ≤ Real.exp (-(ω_min * V_lo * wa ^ 2)) := by
      apply Real.exp_le_exp.mpr
      have h1 : ω_min * V_lo ≤ ω * v := mul_le_mul hωmin_le hVlo hVlo0 hω_pos.le
      have h2 : wa ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hwa0 hw_lo.le 2
      have h3 : ω_min * V_lo * wa ^ 2 ≤ ω * v * w ^ 2 :=
        mul_le_mul h1 h2 (sq_nonneg wa) (mul_nonneg hω_pos.le hv_nn)
      linarith
    have ht1 : (Real.exp X - 1) ^ 2 ≤ ((1 / 2) * cA4_max * S4_w * Real.exp x4) ^ 2 * w ^ 2 := by
      have h1 := abs_exp_sub_one_le X
      have h2 : |X| * Real.exp |X| ≤ ((1 / 2) * cA4_max * S4_w * Real.exp x4) * w := by
        have hw3 : w ^ 3 ≤ wb ^ 3 := pow_le_pow_left₀ hw_pos.le hw_hi 3
        have hXw : |X| ≤ (1 / 2) * cA4_max * S4_w * w := by
          dsimp [S4_w]
          calc |X| ≤ (1 / 2) * cA4_max * V_hi * α ^ 2 * w ^ 4 := hX_abs
            _ = (1 / 2) * cA4_max * (V_hi * α ^ 2 * w ^ 3) * w := by ring
            _ ≤ (1 / 2) * cA4_max * (V_hi * α ^ 2 * wb ^ 3) * w := by gcongr
        have heX : Real.exp |X| ≤ Real.exp x4 := Real.exp_le_exp.mpr hX_le_x4
        have hmul := mul_le_mul hXw heX (Real.exp_pos _).le (by positivity)
        linarith
      have hsq : |Real.exp X - 1| ^ 2 ≤ (((1 / 2) * cA4_max * S4_w * Real.exp x4) * w) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (h1.trans h2) 2
      rw [sq_abs, mul_pow] at hsq; exact hsq
    have ht2 : Real.exp (2 * X) * (Real.exp RA - 1) ≤
        Real.exp (2 * x4 + EA) * (KA * V_hi * α ^ 4 * wb ^ 4) * w ^ 2 := by
      have hRA_exp : Real.exp RA - 1 ≤ (KA * (V_hi * α ^ 4 * w ^ 6)) * Real.exp EA :=
        exp_sub_one_le_of_le (by positivity) (hRA_le.trans (mul_le_mul_of_nonneg_left hS6_le hKA0)) hRA_le_EA
      have he2X : Real.exp (2 * X) ≤ Real.exp (2 * x4) :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp hX_le_x4).2])
      have hw4 : w ^ 4 ≤ wb ^ 4 := pow_le_pow_left₀ hw_pos.le hw_hi 4
      calc Real.exp (2 * X) * (Real.exp RA - 1)
          ≤ Real.exp (2 * X) * ((KA * (V_hi * α ^ 4 * w ^ 6)) * Real.exp EA) :=
            mul_le_mul_of_nonneg_left hRA_exp (Real.exp_pos _).le
        _ ≤ Real.exp (2 * x4) * ((KA * (V_hi * α ^ 4 * w ^ 6)) * Real.exp EA) :=
            mul_le_mul_of_nonneg_right he2X (by positivity)
        _ = (Real.exp (2 * x4) * Real.exp EA) * (KA * V_hi * α ^ 4 * w ^ 4) * w ^ 2 := by ring
        _ = Real.exp (2 * x4 + EA) * (KA * V_hi * α ^ 4 * w ^ 4) * w ^ 2 := by rw [← Real.exp_add]
        _ ≤ Real.exp (2 * x4 + EA) * (KA * V_hi * α ^ 4 * wb ^ 4) * w ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw4 (by positivity)) (Real.exp_pos _).le)
              (sq_nonneg w)
    have ht3 : 2 * Real.exp X * (1 - Real.exp RB) ≤
        2 * Real.exp x4 * (KB * V_hi * α ^ 4 * wb ^ 4) * w ^ 2 := by
      have h1RB : 1 - Real.exp RB ≤ KB * (V_hi * α ^ 4 * w ^ 6) := by
        have hlin := Real.add_one_le_exp RB
        have h2 := mul_le_mul_of_nonneg_left hS6_le hKB0
        linarith
      have heX : Real.exp X ≤ Real.exp x4 := Real.exp_le_exp.mpr (abs_le.mp hX_le_x4).2
      have hw4 : w ^ 4 ≤ wb ^ 4 := pow_le_pow_left₀ hw_pos.le hw_hi 4
      calc 2 * Real.exp X * (1 - Real.exp RB)
          ≤ 2 * Real.exp X * (KB * (V_hi * α ^ 4 * w ^ 6)) :=
            mul_le_mul_of_nonneg_left h1RB (by positivity)
        _ ≤ 2 * Real.exp x4 * (KB * (V_hi * α ^ 4 * w ^ 6)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heX (by norm_num)) (by positivity)
        _ = 2 * Real.exp x4 * (KB * V_hi * α ^ 4 * w ^ 4) * w ^ 2 := by ring
        _ ≤ 2 * Real.exp x4 * (KB * V_hi * α ^ 4 * wb ^ 4) * w ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw4 (by positivity)) (by positivity))
              (sq_nonneg w)
    have hsum_bd : (Real.exp X - 1) ^ 2 + Real.exp (2 * X) * (Real.exp RA - 1) +
        2 * Real.exp X * (1 - Real.exp RB) ≤
        (((1 / 2) * cA4_max * S4_w * Real.exp x4) ^ 2 +
          Real.exp (2 * x4 + EA) * (KA * V_hi * α ^ 4 * wb ^ 4) +
          2 * Real.exp x4 * (KB * V_hi * α ^ 4 * wb ^ 4)) * w ^ 2 := by linarith
    have hinner_nn : 0 ≤ ((1 / 2) * cA4_max * S4_w * Real.exp x4) ^ 2 +
        Real.exp (2 * x4 + EA) * (KA * V_hi * α ^ 4 * wb ^ 4) +
        2 * Real.exp x4 * (KB * V_hi * α ^ 4 * wb ^ 4) := by positivity
    calc Real.exp (-(ω * v * w ^ 2)) *
          ((Real.exp X - 1) ^ 2 + Real.exp (2 * X) * (Real.exp RA - 1) +
            2 * Real.exp X * (1 - Real.exp RB))
        ≤ Real.exp (-(ω * v * w ^ 2)) *
          ((((1 / 2) * cA4_max * S4_w * Real.exp x4) ^ 2 +
            Real.exp (2 * x4 + EA) * (KA * V_hi * α ^ 4 * wb ^ 4) +
            2 * Real.exp x4 * (KB * V_hi * α ^ 4 * wb ^ 4)) * w ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_bd (Real.exp_pos _).le
      _ ≤ Real.exp (-(ω_min * V_lo * wa ^ 2)) *
          ((((1 / 2) * cA4_max * S4_w * Real.exp x4) ^ 2 +
            Real.exp (2 * x4 + EA) * (KA * V_hi * α ^ 4 * wb ^ 4) +
            2 * Real.exp x4 * (KB * V_hi * α ^ 4 * wb ^ 4)) * w ^ 2) :=
          mul_le_mul_of_nonneg_right he0_le (by positivity)
      _ = rad * w ^ 2 := by dsimp [rad]; ring
  split_ifs with hwa_pos
  · refine le_min ?_ hrad_bd
    have hE2 : E (fun x => ((T r (fun y => Real.sin (w * Y y)) x -
        Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) / w) ^ 2) ≤ (2 / wa) ^ 2 := by
      calc E (fun x => ((T r (fun y => Real.sin (w * Y y)) x -
            Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) / w) ^ 2)
          ≤ E (fun _ : ι → Bool => (2 / wa) ^ 2) := by
            refine E_mono fun x => ?_
            have h1 : |T r (fun y => Real.sin (w * Y y)) x -
                Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)| / w ≤ 2 / wa :=
              calc |T r (fun y => Real.sin (w * Y y)) x -
                    Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)| / w
                  ≤ 2 / w := div_le_div_of_nonneg_right (abs_D_sin_le_two a hr0 hr1 w x) hw_pos.le
                _ ≤ 2 / wa := div_le_div_of_nonneg_left (by norm_num) hwa_pos hw_lo.le
            rw [← sq_abs, abs_div, abs_of_pos hw_pos]
            exact sq_le_sq' (by linarith [div_nonneg (abs_nonneg (T r (fun y => Real.sin (w * Y y)) x -
              Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x))) hw_pos.le]) h1
        _ = (2 / wa) ^ 2 := E_const _
    calc Real.sqrt _ ≤ Real.sqrt ((2 / wa) ^ 2) := Real.sqrt_le_sqrt hE2
      _ = 2 / wa := Real.sqrt_sq (by positivity)
  · exact hrad_bd

/-- Uniform upper bound on `√(E[G(w)²])` for `w > 0` (used for integrability on `(0, Ω_cut]`). -/
private lemma erf_diff_norm_le_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {β₀ r w : ℝ} (hβ₀ : 0 < β₀) (hr0 : 0 < r) (hr1 : r < 1) (hw : 0 < w) :
    let Y := radSum a
    let v := pow_sum a 2
    let ω := 1 - r ^ 2
    let M_Y : ℝ := ∑ j : ι, |a j|
    let G : ℝ → (ι → Bool) → ℝ := fun w x =>
      (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
        (T r (fun y => Real.sin (w * Y y)) x - Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x))
    Real.sqrt (E (fun x => G w x ^ 2)) ≤ (2 / Real.pi) * (2 * M_Y) := by
  intro Y v ω M_Y G
  have hM_nn : 0 ≤ M_Y := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hY_le_M : ∀ y : ι → Bool, |Y y| ≤ M_Y := fun y => by
    dsimp [Y, radSum, M_Y]
    calc |∑ j : ι, a j * sgn (y j)| ≤ ∑ j : ι, |a j * sgn (y j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : ι, |a j| := Finset.sum_congr rfl fun j _ => by
            rw [abs_mul]; cases y j <;> simp [sgn]
  have hG_abs : ∀ x : ι → Bool, |G w x| ≤ (2 / Real.pi) * (2 * M_Y) := by
    intro x
    have hT_sin : |T r (fun y => Real.sin (w * Y y)) x| ≤ w * M_Y := by
      unfold T
      calc |∑ y : ι → Bool, (∏ i, kfac r (x i) (y i)) * Real.sin (w * Y y)|
          ≤ ∑ y : ι → Bool, |(∏ i, kfac r (x i) (y i)) * Real.sin (w * Y y)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y : ι → Bool, (∏ i, kfac r (x i) (y i)) * (w * M_Y) := by
            refine Finset.sum_le_sum fun y _ => ?_
            have hk_nn : 0 ≤ ∏ i, kfac r (x i) (y i) := Finset.prod_nonneg fun i _ => by
              unfold kfac; split_ifs <;> linarith
            rw [abs_mul, abs_of_nonneg hk_nn]
            apply mul_le_mul_of_nonneg_left _ hk_nn
            calc |Real.sin (w * Y y)| ≤ |w * Y y| := Real.abs_sin_le_abs
              _ = w * |Y y| := by rw [abs_mul, abs_of_pos hw]
              _ ≤ w * M_Y := mul_le_mul_of_nonneg_left (hY_le_M y) hw.le
        _ = w * M_Y := by rw [← Finset.sum_mul, kernel_sum_one, one_mul]
    have hR_sin : |Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)| ≤ w * M_Y := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-(ω * v * w ^ 2 / 2)) ≤ 1 := by
        have hω : 0 < ω := by dsimp [ω]; nlinarith
        have hv : 0 ≤ v := pow_sum_two_nonneg a
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      calc Real.exp (-(ω * v * w ^ 2 / 2)) * |Real.sin (r * w * Y x)|
          ≤ 1 * |r * w * Y x| := mul_le_mul hexp1 Real.abs_sin_le_abs (abs_nonneg _) zero_le_one
        _ = r * w * |Y x| := by rw [one_mul, abs_mul, abs_mul, abs_of_pos hr0, abs_of_pos hw]
        _ ≤ 1 * w * M_Y := by
            have h1 : r * w ≤ 1 * w := mul_le_mul_of_nonneg_right hr1.le hw.le
            exact mul_le_mul h1 (hY_le_M x) (abs_nonneg _) (by positivity)
        _ = w * M_Y := by ring
    have hD_le : |T r (fun y => Real.sin (w * Y y)) x -
        Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)| ≤ 2 * (w * M_Y) :=
      (abs_sub _ _).trans (by linarith)
    have hexp1 : Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg w)) (by positivity))
    dsimp [G]
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi), abs_div,
      abs_of_pos (Real.exp_pos _), abs_of_pos hw]
    calc (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
          |T r (fun y => Real.sin (w * Y y)) x -
            Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)|
        ≤ (2 / Real.pi) * (1 / w) * (2 * (w * M_Y)) := by gcongr
      _ = (2 / Real.pi) * (2 * M_Y) := by field_simp [hw.ne']
  have hE_le : E (fun x => G w x ^ 2) ≤ ((2 / Real.pi) * (2 * M_Y)) ^ 2 := by
    calc E (fun x => G w x ^ 2) ≤ E (fun _ : ι → Bool => ((2 / Real.pi) * (2 * M_Y)) ^ 2) := by
          refine E_mono fun x => ?_
          rw [← sq_abs (G w x)]
          exact sq_le_sq' (by linarith [abs_nonneg (G w x), hG_abs x]) (hG_abs x)
      _ = ((2 / Real.pi) * (2 * M_Y)) ^ 2 := E_const _
  calc Real.sqrt (E (fun x => G w x ^ 2))
      ≤ Real.sqrt (((2 / Real.pi) * (2 * M_Y)) ^ 2) := Real.sqrt_le_sqrt hE_le
    _ = (2 / Real.pi) * (2 * M_Y) := Real.sqrt_sq (by positivity)

/-- **Panel Discretization Bound `E_disc` (Proposition 5.6(2)(ii)):**
For any contiguous panel cover `IsPanelCover 0 (u₁ / α) panels`,
`‖∫_{w ∈ (0, u₁/α]} (2/π) (e^{-w²/(4 β₀²)} / w) D_sin(w) dw‖₂ ≤ erfDiscBound ... panels`. -/
theorem erf_disc_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {β₀ r r_hi V_lo V_hi α u₁ cA4_max KA KB : ℝ} {panels : List (ℝ × ℝ)}
    (hβ₀ : 0 < β₀) (hr0 : 0 < r) (hrhi : r ≤ r_hi) (hrhi1 : r_hi < 1)
    (hVlo0 : 0 ≤ V_lo) (hVlo : V_lo ≤ pow_sum a 2) (hVhi : pow_sum a 2 ≤ V_hi)
    (hα : 0 < α) (ha_le : ∀ j, |a j| ≤ α)
    (_hu₁_pos : 0 < u₁) (hu₁_cond : 0 < 1 - u₁ ^ 2 / 3)
    (ha46 : 30 * (1 + 3 * r ^ 2) ≥ (1 + 10 * r ^ 2 + 5 * r ^ 4) * u₁ ^ 2)
    (hy_lt1 : ((1 - r ^ 2) / 2) * u₁ ^ 2 < 1)
    (hcA4 : |(1 - r ^ 2) * (3 * r ^ 2 - 1) / 6| ≤ cA4_max)
    (hKA0 : 0 ≤ KA)
    (hKA : (1 - r ^ 2) * (u₁ ^ 2 / 315 - 2 / 45) + (1 - r ^ 2) ^ 2 / 3 -
        (1 - r ^ 2) ^ 3 / 3 * (1 - u₁ ^ 2 / 3) ^ 3 ≤ KA)
    (hKB0 : 0 ≤ KB)
    (hKB : let ω := 1 - r ^ 2; let a2 := ω / 2; let a4 := ω * (1 + 3 * r ^ 2) / 24
        let a6 := ω * (1 + 10 * r ^ 2 + 5 * r ^ 4) / 720
        a6 - a2 * a4 + (a4 ^ 2 + 2 * a2 * a6) / 2 * u₁ ^ 2 + a6 ^ 2 / 2 * u₁ ^ 6 +
          a2 ^ 3 / (3 * (1 - a2 * u₁ ^ 2)) ≤ KB)
    (hpanels : IsPanelCover 0 (u₁ / α) panels) :
    let Y := radSum a
    let v := pow_sum a 2
    let ω := 1 - r ^ 2
    let G : ℝ → (ι → Bool) → ℝ := fun w x =>
      (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
        (T r (fun y => Real.sin (w * Y y)) x - Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x))
    Real.sqrt (E (fun x => (∫ w in Ioc 0 (u₁ / α), G w x) ^ 2)) ≤
      erfDiscBound β₀ (1 - r_hi ^ 2) V_lo V_hi α cA4_max KA KB panels := by
  intro Y v ω G
  set Ω_cut : ℝ := u₁ / α
  have hr1 : r < 1 := lt_of_le_of_lt hrhi hrhi1
  have hG_int : ∀ x : ι → Bool, IntegrableOn (fun w => G w x) (Ioc 0 Ω_cut) volume := fun x =>
    (integrableOn_erf_diff_integrand a hβ₀ hr0 hr1 x).mono_set Set.Ioc_subset_Ioi_self
  have hcont_N : ContinuousOn (fun w => Real.sqrt (E (fun x => G w x ^ 2))) (Ioc 0 Ω_cut) :=
    continuousOn_erf_diff_norm a β₀ r fun w hw => ne_of_gt hw.1
  have hN_int : IntegrableOn (fun w => Real.sqrt (E (fun x => G w x ^ 2))) (Ioc 0 Ω_cut) volume :=
    (integrableOn_const (C := (2 / Real.pi) * (2 * ∑ j : ι, |a j|)) (hs := measure_Ioc_lt_top.ne)).mono'
      (hcont_N.aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun w hw => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact erf_diff_norm_le_const a hβ₀ hr0 hr1 hw.1))
  have hmink := sqrt_E_integral_sq_le hG_int hN_int
  refine hmink.trans ?_
  rw [setIntegral_Ioc_panelCover hpanels hN_int]
  unfold erfDiscBound
  suffices hsub : ∀ {a₀ b₀ : ℝ} {ps : List (ℝ × ℝ)},
      0 ≤ a₀ → b₀ ≤ Ω_cut → IsPanelCover a₀ b₀ ps →
      IntegrableOn (fun w => Real.sqrt (E (fun x => G w x ^ 2))) (Ioc a₀ b₀) volume →
      (ps.map fun p => ∫ w in Ioc p.1 p.2, Real.sqrt (E (fun x => G w x ^ 2))).sum ≤
      (2 / Real.pi) * (ps.map fun p =>
        erfPanelTerm β₀ (1 - r_hi ^ 2) V_lo V_hi α cA4_max KA KB p.1 p.2).sum from
    hsub le_rfl le_rfl hpanels hN_int
  intro a₀ b₀ ps ha₀ hb₀ hcov hInt
  induction hcov with
  | nil _ => simp
  | @cons wa wb z rest hwa_wb hrest ih =>
    have hwb_z : wb ≤ z := hrest.le
    have hInt1 : IntegrableOn (fun w => Real.sqrt (E (fun x => G w x ^ 2))) (Ioc wa wb) volume :=
      hInt.mono_set (Set.Ioc_subset_Ioc_right hwb_z)
    have hInt2 : IntegrableOn (fun w => Real.sqrt (E (fun x => G w x ^ 2))) (Ioc wb z) volume :=
      hInt.mono_set (Set.Ioc_subset_Ioc_left hwa_wb)
    simp only [List.map_cons, List.sum_cons, mul_add]
    refine add_le_add ?_ (ih (ha₀.trans hwa_wb) hb₀ hInt2)
    set S4_w := V_hi * α ^ 2 * wb ^ 3
    set x4 := (1 / 2) * cA4_max * S4_w * wb
    set EA := KA * V_hi * α ^ 4 * wb ^ 6
    set rad := Real.exp (-((1 - r_hi ^ 2) * V_lo * wa ^ 2)) *
      (((1 / 2) * cA4_max * S4_w * Real.exp x4) ^ 2 +
       Real.exp (2 * x4 + EA) * (KA * V_hi * α ^ 4 * wb ^ 4) +
       2 * Real.exp x4 * (KB * V_hi * α ^ 4 * wb ^ 4))
    set ratio := if 0 < wa then min (2 / wa) (Real.sqrt rad) else Real.sqrt rad
    set C : ℝ := (2 / Real.pi) * Real.exp (-(wa ^ 2) / (4 * β₀ ^ 2)) * ratio
    have hpanel_pt : ∀ w ∈ Ioc wa wb, Real.sqrt (E (fun x => G w x ^ 2)) ≤ C := by
      intro w hw
      have hG_eq : Real.sqrt (E (fun x => G w x ^ 2)) =
          (2 / Real.pi) * Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) *
            Real.sqrt (E (fun x => ((T r (fun y => Real.sin (w * Y y)) x -
              Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) / w) ^ 2)) := by
        have hsq : (fun x => G w x ^ 2) = fun x =>
            ((2 / Real.pi) * Real.exp (-(w ^ 2) / (4 * β₀ ^ 2))) ^ 2 *
              ((T r (fun y => Real.sin (w * Y y)) x -
                Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) / w) ^ 2 := by
          funext x; dsimp [G]; ring
        rw [hsq, E_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      rw [hG_eq]
      have hexp_le : Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) ≤ Real.exp (-(wa ^ 2) / (4 * β₀ ^ 2)) := by
        apply Real.exp_le_exp.mpr
        have hwa2 : wa ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ ha₀ hw.1.le 2
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hratio_bd := D_sin_norm_div_w_le a hr0 hrhi hrhi1 hVlo0 hVlo hVhi hα ha_le
        hu₁_cond ha46 hy_lt1 hcA4 hKA0 hKA hKB0 hKB ha₀ hw.1 hw.2 (hwb_z.trans hb₀)
      have h1 : (2 / Real.pi) * Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) ≤
          (2 / Real.pi) * Real.exp (-(wa ^ 2) / (4 * β₀ ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
      exact mul_le_mul h1 hratio_bd (Real.sqrt_nonneg _) (by positivity)
    calc ∫ w in Ioc wa wb, Real.sqrt (E (fun x => G w x ^ 2))
        ≤ ∫ _w in Ioc wa wb, C :=
          setIntegral_mono_on hInt1 (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpanel_pt
      _ = (wb - wa) * C := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hwa_wb]
      _ = (2 / Real.pi) * erfPanelTerm β₀ (1 - r_hi ^ 2) V_lo V_hi α cA4_max KA KB wa wb := by
          unfold erfPanelTerm; dsimp [C, ratio, rad, EA, x4, S4_w]; ring

end YuQ9.Tails


