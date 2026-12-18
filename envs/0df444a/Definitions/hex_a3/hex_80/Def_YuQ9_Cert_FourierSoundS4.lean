-- Prove2me | Definitions.hex_a3.hex_80.Def_YuQ9_Cert_FourierSoundS4
-- name    : YuQ9_Cert_FourierSoundS4
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T12:32:02.824734+00:00
-- url     : https://prove2.me/theorems/a380cc87-f529-5029-baaf-c48a8390b98d
-- title:
--   Upstream lift: YuQ9.Cert.FourierSoundS4
-- statement:
--   Verbatim lift of the upstream file YuQ9.Cert.FourierSoundS4 from the symmetric-q-stability-lean Lean 4 release (arXiv:2612.11578). The file states: Clean single-tangent lower bound on `ψ_k` for `x ∈ ((k - 1/2) π, min (k π) xMax]`. -/ The card preserves the upstream text exactly, with only the import lines rewritten to the platform's card module names.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Definitions.hex_89.hex_ea.Def_QStab_Cert_NatRatCore
import Definitions.hex_82.hex_26.Def_QStab_Cert_Pair_JetSound
import Definitions.hex_51.hex_f2.Def_QStab_Stage2_Cont_Cert_CheckerSound
import Definitions.hex_74.hex_78.Def_YuHalf_Check2_Reg4_Common
import Definitions.hex_9d.hex_f6.Def_YuQ9_Base97_Equalities
import Definitions.hex_51.hex_fc.Def_YuQ9_Cert_Base97EvalRows
import Definitions.hex_c2.hex_09.Def_YuQ9_Cert_FourierSoundCore
import Definitions.hex_70.hex_da.Def_YuQ9_Cert_Poly3DKronSound
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Variables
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
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Order.Filter.Defs
import Mathlib.Data.Set.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs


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


