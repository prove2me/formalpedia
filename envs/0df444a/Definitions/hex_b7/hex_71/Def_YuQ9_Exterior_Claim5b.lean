-- Prove2me | Definitions.hex_b7.hex_71.Def_YuQ9_Exterior_Claim5b
-- name    : YuQ9_Exterior_Claim5b
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T15:26:31.55035+00:00
-- url     : https://prove2.me/theorems/b77142b2-7b37-52c9-a2bf-ee7496d18b40
-- title:
--   Upstream lift: YuQ9.Exterior.Claim5b
-- statement:
--   Verbatim lift of the upstream file YuQ9.Exterior.Claim5b from the symmetric-q-stability-lean Lean 4 release (arXiv:2612.11578). The file states: First derivative of `F₉(u) = 36 u² + 126 u⁴ + 84 u⁶ + 9 u⁸`. -/ The card preserves the upstream text exactly, with only the import lines rewritten to the platform's card module names.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Definitions.hex_89.hex_ea.Def_QStab_Cert_NatRatCore
import Definitions.hex_82.hex_26.Def_QStab_Cert_Pair_JetSound
import Definitions.hex_26.hex_ff.Def_QStab_Stage2_Cont_Cert_Checker
import Definitions.hex_37.hex_4e.Def_QStab_Stage2_Cont_Defs
import Definitions.hex_9d.hex_f6.Def_YuQ9_Base97_Equalities
import Definitions.hex_de.hex_02.Def_YuQ9_E810
import Definitions.hex_6d.hex_84.Def_YuQ9_Exterior_Claim1
import Definitions.hex_a3.hex_c7.Def_YuQ9_Exterior_Claim5bEval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Finset.Defs


/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.Claim5b`: High-Correlation `[99/100, 1)` Courtade–Kumar Tail (Proposition 2.5)

Proves the near-`1` band of **Proposition 2.5 (Claim 5b)** of `refs/yu_q9_end_to_end_proof.tex`:
For every `N ≥ 0`, every balanced Boolean function `g : (Fin N → Bool) → ℝ` with
`W_1(g) ≤ 29 / 32`, and every `ρ ∈ [99/100, 1)`:
`YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ`.

Also exports the direct wrapper taking `hPSK : PeanoSteinKhintchine` + `IsMonotone g` +
`DistToDictatorsGe g (1/32)` via `claim1_structural_cap`.

Uses:
* `YuQ9.yuBalancedCKBounded` (already verified in `YuQ9.HeadlineH0`),
* the exact Parseval quadratic bound `E[(1 - U)(1 + U - ρ²)] ≥ (1 - ρ)(1 + ρ - W ρ²)`,
* pure-kernel `Ball96Ext` certificates in `YuQ9.Exterior.Claim5bEval` covering the `10`
  contiguous discrete Courtade–Kumar intervals on `[99/100, 9999/10000]` and the closed-form
  analytic tail on `[9999/10000, 1)`.
-/

namespace YuQ9.Exterior

open Finset
open YuHalf.Cert
open YuQ9.Exterior.Claim5bEval

/-! ## 1. Real Potential Functions, Derivatives, and 2nd-Order Taylor Upper Bound -/

/-- First derivative of `F₉(u) = 36 u² + 126 u⁴ + 84 u⁶ + 9 u⁸`. -/
def F9p (u : ℝ) : ℝ :=
  72 * u + 504 * u ^ 3 + 504 * u ^ 5 + 72 * u ^ 7

/-- Second derivative of `F₉(u)`. -/
def F9pp (u : ℝ) : ℝ :=
  72 + 1512 * u ^ 2 + 2520 * u ^ 4 + 504 * u ^ 6

/-- Pointwise Courtade–Kumar defect potential
`Φ(u) = c₂ (1 - u)(1 + u - rl²) + c₃ h₂((1 + u)/2) - (255 - F₉(u))`. -/
noncomputable def phiR (c2 c3 rl2 u : ℝ) : ℝ :=
  c2 * (1 - u) * (1 + u - rl2) + c3 * YuQ9.Spec.h2 ((1 + u) / 2) - (255 - YuQ9.Spec.F9 u)

/-- First derivative `Φ'(u)`. -/
noncomputable def phipR (c2 c3 rl2 u : ℝ) : ℝ :=
  c2 * (rl2 - 2 * u) + (c3 / 2) * Real.log ((1 - u) / (1 + u)) + F9p u

/-- Second derivative `Φ''(u)`. -/
noncomputable def phippR (c2 c3 u : ℝ) : ℝ :=
  -2 * c2 - c3 / (1 - u ^ 2) + F9pp u

private lemma hasDerivAt_F9 (u : ℝ) : HasDerivAt YuQ9.Spec.F9 (F9p u) u := by
  unfold YuQ9.Spec.F9 F9p
  have h2 := (hasDerivAt_pow 2 u).const_mul (36 : ℝ)
  have h4 := (hasDerivAt_pow 4 u).const_mul (126 : ℝ)
  have h6 := (hasDerivAt_pow 6 u).const_mul (84 : ℝ)
  have h8 := (hasDerivAt_pow 8 u).const_mul (9 : ℝ)
  exact (((h2.add h4).add h6).add h8).congr_deriv (by ring)

private lemma hasDerivAt_F9p (u : ℝ) : HasDerivAt F9p (F9pp u) u := by
  unfold F9p F9pp
  have h1 := (hasDerivAt_id u).const_mul (72 : ℝ)
  have h3 := (hasDerivAt_pow 3 u).const_mul (504 : ℝ)
  have h5 := (hasDerivAt_pow 5 u).const_mul (504 : ℝ)
  have h7 := (hasDerivAt_pow 7 u).const_mul (72 : ℝ)
  exact (((h1.add h3).add h5).add h7).congr_deriv (by ring)

private lemma hasDerivAt_phiR (c2 c3 rl2 : ℝ) {u : ℝ} (hu_lo : -1 < u) (hu_hi : u < 1) :
    HasDerivAt (phiR c2 c3 rl2) (phipR c2 c3 rl2 u) u := by
  have h1 : HasDerivAt (fun x : ℝ => c2 * (1 - x) * (1 + x - rl2)) (c2 * (rl2 - 2 * u)) u := by
    have hpoly : (fun x : ℝ => c2 * (1 - x) * (1 + x - rl2)) =
        fun x => c2 * (1 - rl2) + (c2 * rl2) * x + (-c2) * x ^ 2 := by
      funext x; ring
    rw [hpoly]
    have ha := hasDerivAt_const u (c2 * (1 - rl2))
    have hb := (hasDerivAt_id u).const_mul (c2 * rl2)
    have hc := (hasDerivAt_pow 2 u).const_mul (-c2)
    exact ((ha.add hb).add hc).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => c3 * YuQ9.Spec.h2 ((1 + x) / 2))
      ((c3 / 2) * Real.log ((1 - u) / (1 + u))) u := by
    have hlin : HasDerivAt (fun x : ℝ => (1 + x) / 2) (1 / 2) u := by
      have := ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).div_const 2
      exact this.congr_deriv (by ring)
    have hh2 : HasDerivAt h2Real (Real.log ((1 - (1 + u) / 2) / ((1 + u) / 2))) ((1 + u) / 2) :=
      hasDerivAt_h2Real (by linarith) (by linarith)
    have hcomp := (hh2.comp u hlin).const_mul c3
    have hratio : (1 - (1 + u) / 2) / ((1 + u) / 2) = (1 - u) / (1 + u) := by
      have hpos : (1 + u : ℝ) ≠ 0 := by linarith
      field_simp [hpos]; ring
    rw [hratio] at hcomp
    exact hcomp.congr_deriv (by ring)
  have h3 : HasDerivAt (fun x : ℝ => 255 - YuQ9.Spec.F9 x) (-F9p u) u := by
    have := (hasDerivAt_const u (255 : ℝ)).sub (hasDerivAt_F9 u)
    exact this.congr_deriv (by ring)
  unfold phiR phipR
  exact ((h1.add h2).sub h3).congr_deriv (by ring)

private lemma hasDerivAt_phipR (c2 c3 rl2 : ℝ) {u : ℝ} (hu_lo : -1 < u) (hu_hi : u < 1) :
    HasDerivAt (phipR c2 c3 rl2) (phippR c2 c3 u) u := by
  have h1 : HasDerivAt (fun x : ℝ => c2 * (rl2 - 2 * x)) (-2 * c2) u := by
    have ha := hasDerivAt_const u rl2
    have hb := (hasDerivAt_id u).const_mul (2 : ℝ)
    exact ((ha.sub hb).const_mul c2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => (c3 / 2) * Real.log ((1 - x) / (1 + x)))
      (-c3 / (1 - u ^ 2)) u := by
    have h1mu : (1 - u : ℝ) ≠ 0 := by linarith
    have h1pu : (1 + u : ℝ) ≠ 0 := by linarith
    have hnum : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have hden : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by
      simpa using (hasDerivAt_id u).const_add (1 : ℝ)
    have hquot : HasDerivAt (fun x : ℝ => (1 - x) / (1 + x))
        (((-1) * (1 + u) - (1 - u) * 1) / (1 + u) ^ 2) u :=
      hnum.div hden h1pu
    have hqpos : (1 - u) / (1 + u) ≠ 0 := div_ne_zero h1mu h1pu
    have hlog := (hquot.log hqpos).const_mul (c3 / 2)
    refine hlog.congr_deriv ?_
    have h1u2 : (1 - u ^ 2 : ℝ) ≠ 0 := by
      have : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
      rw [this]; exact mul_ne_zero h1mu h1pu
    field_simp [h1mu, h1pu, h1u2]; ring
  unfold phipR phippR
  exact ((h1.add h2).add (hasDerivAt_F9p u)).congr_deriv (by ring)

/-- Second-order Taylor upper bound on `[a, b]` from a uniform upper bound `M ≥ 0` on `f''`:
`f(u) ≤ f(m) + |f'(m)| h + (1/2) M h²` where `m = (a + b)/2` and `h = (b - a)/2`. -/
private lemma taylor2_ub_of_deriv2_le {f f' f'' : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Set.Icc a b, f'' x ≤ M) :
    ∀ u ∈ Set.Icc a b,
      f u ≤ f ((a + b) / 2) + |f' ((a + b) / 2)| * ((b - a) / 2) +
        (1 / 2) * M * ((b - a) / 2) ^ 2 := by
  set m : ℝ := (a + b) / 2
  set h : ℝ := (b - a) / 2
  have hm_mem : m ∈ Set.Icc a b := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  let g : ℝ → ℝ := fun x => f m + f' m * (x - m) + (1 / 2) * M * (x - m) ^ 2 - f x
  let g' : ℝ → ℝ := fun x => f' m + M * (x - m) - f' x
  have hg_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x := fun x hx => by
    have hxm : HasDerivAt (fun t : ℝ => t - m) 1 x := by
      simpa using (hasDerivAt_id x).sub_const m
    have hlin : HasDerivAt (fun t : ℝ => f' m * (t - m)) (f' m) x := by
      simpa using hxm.const_mul (f' m)
    have hquad : HasDerivAt (fun t : ℝ => (1 / 2) * M * (t - m) ^ 2) (M * (x - m)) x := by
      have hp := (hxm.pow 2).const_mul ((1 / 2) * M)
      exact hp.congr_deriv (by ring)
    exact (((hasDerivAt_const x (f m)).add hlin).add hquad).sub (hf x hx)
      |>.congr_deriv (by simp only [g']; ring)
  have hg'_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt g' (M - f'' x) x := fun x hx => by
    have hxm : HasDerivAt (fun t : ℝ => t - m) 1 x := by
      simpa using (hasDerivAt_id x).sub_const m
    have hlin : HasDerivAt (fun t : ℝ => M * (t - m)) M x := by
      simpa using hxm.const_mul M
    exact ((hasDerivAt_const x (f' m)).add hlin).sub (hf' x hx)
      |>.congr_deriv (by ring)
  have hg'm : g' m = 0 := by simp [g']
  have hgm : g m = 0 := by simp [g]
  have hg'_mono : MonotoneOn g' (Set.Icc a b) := by
    intro x hx y hy hxy
    have hsub : Set.Icc x y ⊆ Set.Icc a b := fun t ht => ⟨le_trans hx.1 ht.1, le_trans ht.2 hy.2⟩
    exact le_of_hasDerivAt_nonneg hxy
      (fun t ht => (hg'_deriv t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => hg'_deriv t (hsub ⟨ht.1.le, ht.2.le⟩))
      (fun t ht => by linarith [hbound t (hsub ⟨ht.1.le, ht.2.le⟩)])
  intro u hu
  have hgu : 0 ≤ g u := by
    rcases le_total m u with hmu | hum
    · have hsub : Set.Icc m u ⊆ Set.Icc a b := fun t ht => ⟨le_trans hm_mem.1 ht.1, le_trans ht.2 hu.2⟩
      have hle := le_of_hasDerivAt_nonneg hmu
        (fun t ht => (hg_deriv t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht => hg_deriv t (hsub ⟨ht.1.le, ht.2.le⟩))
        (fun t ht => by
          have := hg'_mono hm_mem (hsub ⟨ht.1.le, ht.2.le⟩) ht.1.le
          linarith [hg'm])
      linarith [hgm]
    · have hsub : Set.Icc u m ⊆ Set.Icc a b := fun t ht => ⟨le_trans hu.1 ht.1, le_trans ht.2 hm_mem.2⟩
      have hle := le_of_hasDerivAt_nonneg hum
        (fun t ht => (hg_deriv t (hsub ht)).neg.continuousAt.continuousWithinAt)
        (fun t ht => (hg_deriv t (hsub ⟨ht.1.le, ht.2.le⟩)).neg)
        (fun t ht => by
          have := hg'_mono (hsub ⟨ht.1.le, ht.2.le⟩) hm_mem ht.2.le
          linarith [hg'm])
      change -g u ≤ -g m at hle
      linarith [hgm]
  have habs : |u - m| ≤ h := by
    rw [abs_le]; simp only [m, h]; constructor <;> linarith [hu.1, hu.2]
  have hlin_le : f' m * (u - m) ≤ |f' m| * h := by
    calc f' m * (u - m) ≤ |f' m * (u - m)| := le_abs_self _
      _ = |f' m| * |u - m| := abs_mul _ _
      _ ≤ |f' m| * h := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
  have hsq_le : (u - m) ^ 2 ≤ h ^ 2 := by
    have hh : 0 ≤ h := by simp only [h]; linarith
    rw [← sq_abs (u - m)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hquad_le : (1 / 2) * M * (u - m) ^ 2 ≤ (1 / 2) * M * h ^ 2 :=
    mul_le_mul_of_nonneg_left hsq_le (by positivity)
  dsimp only [g] at hgu
  linarith

/-! ## 2. Real Soundness of `Claim5bEval` (`Ball96Ext` Operations & `IvTree`) -/

private lemma Bmem_F9B {uB : B} {u : ℝ} (hu : Bmem uB u) :
    Bmem (F9B uB) (YuQ9.Spec.F9 u) := by
  unfold F9B
  rw [B.withStrict_eq]
  have h : YuQ9.Spec.F9 u =
      (((9 * u ^ 2 + 84) * u ^ 2 + 126) * u ^ 2 + 36) * u ^ 2 := by
    unfold YuQ9.Spec.F9; ring
  rw [h]
  have hu2 := Bmem_sq hu
  exact Bmem_mul
    (Bmem_add
      (Bmem_mul
        (Bmem_add
          (Bmem_mul
            (Bmem_add (Bmem_mul (by simpa using Bmem_ofInt 9) hu2) (by simpa using Bmem_ofInt 84))
            hu2)
          (by simpa using Bmem_ofInt 126))
        hu2)
      (by simpa using Bmem_ofInt 36))
    hu2

private lemma Bmem_F9pB {uB : B} {u : ℝ} (hu : Bmem uB u) :
    Bmem (F9pB uB) (F9p u) := by
  unfold F9pB
  rw [B.withStrict_eq]
  have h : F9p u = u * (((72 * u ^ 2 + 504) * u ^ 2 + 504) * u ^ 2 + 72) := by
    unfold F9p; ring
  rw [h]
  have hu2 := Bmem_sq hu
  exact Bmem_mul hu
    (Bmem_add
      (Bmem_mul
        (Bmem_add
          (Bmem_mul
            (Bmem_add (Bmem_mul (by simpa using Bmem_ofInt 72) hu2) (by simpa using Bmem_ofInt 504))
            hu2)
          (by simpa using Bmem_ofInt 504))
        hu2)
      (by simpa using Bmem_ofInt 72))

private lemma Bmem_F9ppB {uB : B} {u : ℝ} (hu : Bmem uB u) :
    Bmem (F9ppB uB) (F9pp u) := by
  unfold F9ppB
  rw [B.withStrict_eq]
  have h : F9pp u = ((504 * u ^ 2 + 2520) * u ^ 2 + 1512) * u ^ 2 + 72 := by
    unfold F9pp; ring
  rw [h]
  have hu2 := Bmem_sq hu
  exact Bmem_add
    (Bmem_mul
      (Bmem_add
        (Bmem_mul
          (Bmem_add (Bmem_mul (by simpa using Bmem_ofInt 504) hu2) (by simpa using Bmem_ofInt 2520))
          hu2)
        (by simpa using Bmem_ofInt 1512))
      hu2)
    (by simpa using Bmem_ofInt 72)

private lemma Bmem_absB {aB : B} {x : ℝ} (ha : Bmem aB x) :
    Bmem (absB aB) |x| := by
  unfold absB
  rw [abs_eq_max_neg]
  exact Bmem_max ha (Bmem_neg ha)

private lemma Bmem_scaleHalf {aB : B} {x : ℝ} (ha : Bmem aB x) :
    Bmem (B.scalePow2 aB (-1)) (x / 2) := by
  have h := Bmem_scalePow2 ha (-1)
  have he : x * (2 : ℝ) ^ (-1 : Int) = x / 2 := by norm_num; ring
  rwa [he] at h

private lemma Bmem_scaleTwo {aB : B} {x : ℝ} (ha : Bmem aB x) :
    Bmem (B.scalePow2 aB 1) (2 * x) := by
  have h := Bmem_scalePow2 ha 1
  have he : x * (2 : ℝ) ^ (1 : Int) = 2 * x := by norm_num; ring
  rwa [he] at h

private lemma Bmem_phiB {c2B c3B rl2B uB : B} {c2 c3 rl2 u : ℝ}
    (hc2 : Bmem c2B c2) (hc3 : Bmem c3B c3) (hrl2 : Bmem rl2B rl2) (hu : Bmem uB u) :
    Bmem (phiB c2B c3B rl2B uB) (phiR c2 c3 rl2 u) := by
  unfold phiB phiR
  have ht1 : Bmem (B.mul c2B (B.mul (B.sub B.one uB) (B.sub (B.add B.one uB) rl2B)))
      (c2 * (1 - u) * (1 + u - rl2)) := by
    rw [mul_assoc]
    exact Bmem_mul hc2 (Bmem_mul (Bmem_sub Bmem_one hu) (Bmem_sub (Bmem_add Bmem_one hu) hrl2))
  have ht2 : Bmem (B.mul c3B (B.h2Ball (B.scalePow2 (B.add B.one uB) (-1))))
      (c3 * YuQ9.Spec.h2 ((1 + u) / 2)) :=
    Bmem_mul hc3 (Bmem_h2Ball (Bmem_scaleHalf (Bmem_add Bmem_one hu)))
  have ht3 : Bmem (B.sub (B.ofInt 255) (F9B uB)) (255 - YuQ9.Spec.F9 u) :=
    Bmem_sub (by simpa using Bmem_ofInt 255) (Bmem_F9B hu)
  exact Bmem_sub (Bmem_add ht1 ht2) ht3

private lemma Bmem_phipB {c2B c3B rl2B uB : B} {c2 c3 rl2 u : ℝ}
    (hc2 : Bmem c2B c2) (hc3 : Bmem c3B c3) (hrl2 : Bmem rl2B rl2) (hu : Bmem uB u) :
    Bmem (phipB c2B c3B rl2B uB) (phipR c2 c3 rl2 u) := by
  unfold phipB phipR
  have ht1 : Bmem (B.mul c2B (B.sub rl2B (B.scalePow2 uB 1))) (c2 * (rl2 - 2 * u)) :=
    Bmem_mul hc2 (Bmem_sub hrl2 (Bmem_scaleTwo hu))
  have ht2 : Bmem (B.mul (B.scalePow2 c3B (-1)) (B.log (B.div (B.sub B.one uB) (B.add B.one uB))))
      ((c3 / 2) * Real.log ((1 - u) / (1 + u))) :=
    Bmem_mul (Bmem_scaleHalf hc3) (Bmem_log (Bmem_div (Bmem_sub Bmem_one hu) (Bmem_add Bmem_one hu)))
  exact Bmem_add (Bmem_add ht1 ht2) (Bmem_F9pB hu)

private lemma checkPhiLeaf_sound {c2B c3B rl2B capB : B} {c2 c3 rl2 cap : ℝ}
    (hc2 : Bmem c2B c2) (hc3 : Bmem c3B c3) (hc3_nn : 0 ≤ c3)
    (hrl2 : Bmem rl2B rl2) (hcap : Bmem capB cap)
    {aNum bNum den : ℕ} (hab : aNum ≤ bNum) (hbd : bNum < den)
    (hok : checkPhiLeaf c2B c3B rl2B capB aNum bNum den = true) :
    ∀ u ∈ Set.Icc ((aNum : ℝ) / (den : ℝ)) ((bNum : ℝ) / (den : ℝ)),
      phiR c2 c3 rl2 u ≤ cap := by
  unfold checkPhiLeaf at hok
  rw [B.withStrict_eq, B.withStrict_eq, B.withStrict_eq, B.withStrict_eq] at hok
  set a : ℝ := (aNum : ℝ) / (den : ℝ)
  set b : ℝ := (bNum : ℝ) / (den : ℝ)
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) hbd)
  have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hden_pos.le
  have habR : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast hab) hden_pos.le
  have hb1 : b < 1 := (div_lt_one hden_pos).mpr (by exact_mod_cast hbd)
  have hm_eq : ((Nat.add aNum bNum : ℕ) : ℝ) / ((Nat.mul 2 den : ℕ) : ℝ) = (a + b) / 2 := by
    simp only [Nat.add_eq, Nat.mul_eq, a, b]; push_cast; field_simp [hden_pos.ne']
  have hh_eq : ((Nat.sub bNum aNum : ℕ) : ℝ) / ((Nat.mul 2 den : ℕ) : ℝ) = (b - a) / 2 := by
    simp only [Nat.sub_eq, Nat.mul_eq, a, b]
    rw [Nat.cast_sub hab]; push_cast; field_simp [hden_pos.ne']
  have haB : Bmem (B.ofRat (Int.ofNat aNum) den) a := by simpa [a] using Bmem_ofRat (Int.ofNat aNum) den
  have hbB : Bmem (B.ofRat (Int.ofNat bNum) den) b := by simpa [b] using Bmem_ofRat (Int.ofNat bNum) den
  have hmB : Bmem (B.ofRat (Int.ofNat (Nat.add aNum bNum)) (Nat.mul 2 den)) ((a + b) / 2) := by
    rw [← hm_eq]; simpa using Bmem_ofRat (Int.ofNat (Nat.add aNum bNum)) (Nat.mul 2 den)
  have hhB : Bmem (B.ofRat (Int.ofNat (Nat.sub bNum aNum)) (Nat.mul 2 den)) ((b - a) / 2) := by
    rw [← hh_eq]; simpa using Bmem_ofRat (Int.ofNat (Nat.sub bNum aNum)) (Nat.mul 2 den)
  set M2raw : ℝ := F9pp b - 2 * c2 - c3 / (1 - a ^ 2)
  set M2 : ℝ := max 0 M2raw
  have hM2rawB : Bmem (B.sub (B.sub (F9ppB (B.ofRat (Int.ofNat bNum) den)) (B.scalePow2 c2B 1))
      (B.div c3B (B.sub B.one (B.sq (B.ofRat (Int.ofNat aNum) den))))) M2raw :=
    Bmem_sub (Bmem_sub (Bmem_F9ppB hbB) (Bmem_scaleTwo hc2)) (Bmem_div hc3 (Bmem_sub Bmem_one (Bmem_sq haB)))
  have hM2B : Bmem (B.max B.zero _) M2 := Bmem_max Bmem_zero hM2rawB
  have hubB : Bmem _ (phiR c2 c3 rl2 ((a + b) / 2) +
      |phipR c2 c3 rl2 ((a + b) / 2)| * ((b - a) / 2) +
      (M2 * ((b - a) / 2) ^ 2) / 2) :=
    Bmem_add
      (Bmem_add (Bmem_phiB hc2 hc3 hrl2 hmB) (Bmem_mul (Bmem_absB (Bmem_phipB hc2 hc3 hrl2 hmB)) hhB))
      (Bmem_scaleHalf (Bmem_mul hM2B (Bmem_sq hhB)))
  have hub_le : phiR c2 c3 rl2 ((a + b) / 2) +
      |phipR c2 c3 rl2 ((a + b) / 2)| * ((b - a) / 2) +
      (1 / 2) * M2 * ((b - a) / 2) ^ 2 ≤ cap := by
    have hle := B.le_sound hok hubB hcap
    linarith
  have hderiv2_le : ∀ x ∈ Set.Icc a b, phippR c2 c3 x ≤ M2 := by
    intro x hx
    have hx0 : 0 ≤ x := le_trans ha0 hx.1
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 hb1
    have hF9pp : F9pp x ≤ F9pp b := by
      unfold F9pp
      have h2 : x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0 hx.2 2
      have h4 : x ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ hx0 hx.2 4
      have h6 : x ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ hx0 hx.2 6
      linarith
    have h1x2_pos : 0 < 1 - x ^ 2 := by nlinarith
    have h1x2_le : 1 - x ^ 2 ≤ 1 - a ^ 2 := by
      have : a ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ ha0 hx.1 2
      linarith
    have hdiv : c3 / (1 - a ^ 2) ≤ c3 / (1 - x ^ 2) :=
      div_le_div_of_nonneg_left hc3_nn h1x2_pos h1x2_le
    have hraw : phippR c2 c3 x ≤ M2raw := by
      unfold phippR; simp only [M2raw]; linarith
    exact hraw.trans (le_max_right 0 M2raw)
  intro u hu
  have htay := taylor2_ub_of_deriv2_le habR (le_max_left 0 M2raw)
    (fun x hx => hasDerivAt_phiR c2 c3 rl2 (by linarith [hx.1, ha0]) (lt_of_le_of_lt hx.2 hb1))
    (fun x hx => hasDerivAt_phipR c2 c3 rl2 (by linarith [hx.1, ha0]) (lt_of_le_of_lt hx.2 hb1))
    hderiv2_le u hu
  exact htay.trans hub_le

private lemma checkPhiTree_sound {c2B c3B rl2B capB : B} {c2 c3 rl2 cap : ℝ}
    (hc2 : Bmem c2B c2) (hc3 : Bmem c3B c3) (hc3_nn : 0 ≤ c3)
    (hrl2 : Bmem rl2B rl2) (hcap : Bmem capB cap) :
    ∀ (t : IvTree) (aNum bNum den : ℕ),
      aNum ≤ bNum → bNum < den →
      checkPhiTree c2B c3B rl2B capB t aNum bNum den = true →
      ∀ u ∈ Set.Icc ((aNum : ℝ) / (den : ℝ)) ((bNum : ℝ) / (den : ℝ)),
        phiR c2 c3 rl2 u ≤ cap := by
  intro t
  induction t with
  | leaf =>
    intro aNum bNum den hab hbd hok
    exact checkPhiLeaf_sound hc2 hc3 hc3_nn hrl2 hcap hab hbd hok
  | split l r ihl ihr =>
    intro aNum bNum den hab hbd hok u hu
    unfold checkPhiTree at hok
    obtain ⟨hokL, hokR⟩ := band_eq_true_iff.mp hok
    have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) hbd)
    set mid : ℕ := Nat.add aNum bNum
    set den2 : ℕ := Nat.mul 2 den
    have h2a : ((Nat.mul 2 aNum : ℕ) : ℝ) / (den2 : ℝ) = (aNum : ℝ) / (den : ℝ) := by
      simp only [den2, Nat.mul_eq]; push_cast; field_simp [hden_pos.ne']
    have h2b : ((Nat.mul 2 bNum : ℕ) : ℝ) / (den2 : ℝ) = (bNum : ℝ) / (den : ℝ) := by
      simp only [den2, Nat.mul_eq]; push_cast; field_simp [hden_pos.ne']
    rcases le_total u ((mid : ℝ) / (den2 : ℝ)) with hle | hge
    · refine ihl (Nat.mul 2 aNum) mid den2 (by simp [mid]; omega) (by simp [mid, den2]; omega) hokL u ?_
      exact ⟨by rw [h2a]; exact hu.1, hle⟩
    · refine ihr mid (Nat.mul 2 bNum) den2 (by simp [mid]; omega) (by simp [den2]; omega) hokR u ?_
      exact ⟨hge, by rw [h2b]; exact hu.2⟩

/-! ## 3. Elementary Monotonicity, Parseval, and Master Courtade–Kumar Reduction -/

private lemma h2_one_sub (p : ℝ) : YuQ9.Spec.h2 (1 - p) = YuQ9.Spec.h2 p := by
  unfold YuQ9.Spec.h2
  have h : (1 : ℝ) - (1 - p) = p := by ring
  rw [h]; ring

private lemma h2_half_abs (t : ℝ) :
    YuQ9.Spec.h2 ((1 + |t|) / 2) = YuQ9.Spec.h2 ((1 + t) / 2) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht]
    have h : (1 + -t) / 2 = 1 - (1 + t) / 2 := by ring
    rw [h, h2_one_sub]

private lemma F9_abs (t : ℝ) : YuQ9.Spec.F9 |t| = YuQ9.Spec.F9 t := by
  unfold YuQ9.Spec.F9
  have h2 : |t| ^ 2 = t ^ 2 := sq_abs t
  have h4 : |t| ^ 4 = t ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, h2]
  have h6 : |t| ^ 6 = t ^ 6 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, h2]
  have h8 : |t| ^ 8 = t ^ 8 := by rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, pow_mul, h2]
  rw [h2, h4, h6, h8]

private lemma F9_le_255 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : YuQ9.Spec.F9 u ≤ 255 := by
  unfold YuQ9.Spec.F9
  have h2 : u ^ 2 ≤ 1 := pow_le_one₀ hu0 hu1
  have h4 : u ^ 4 ≤ 1 := pow_le_one₀ hu0 hu1
  have h6 : u ^ 6 ≤ 1 := pow_le_one₀ hu0 hu1
  have h8 : u ^ 8 ≤ 1 := pow_le_one₀ hu0 hu1
  linarith

/-- Exact factorization of `(255 - F₉(r)) / (1 - r)` as a positive-coefficient degree-7 polynomial. -/
private lemma F9_255_sub_div_eq {r : ℝ} (hr : r ≠ 1) :
    (255 - YuQ9.Spec.F9 r) / (1 - r) =
      36 * (1 + r) +
      126 * (1 + r + r ^ 2 + r ^ 3) +
      84 * (1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5) +
      9 * (1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5 + r ^ 6 + r ^ 7) := by
  have hne : (1 - r : ℝ) ≠ 0 := sub_ne_zero.mpr hr.symm
  rw [div_eq_iff hne]
  unfold YuQ9.Spec.F9; ring

private lemma F9_255_sub_div_mono {r₁ r₂ : ℝ} (hr₁0 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    (255 - YuQ9.Spec.F9 r₁) / (1 - r₁) ≤ (255 - YuQ9.Spec.F9 r₂) / (1 - r₂) := by
  rw [F9_255_sub_div_eq (by linarith), F9_255_sub_div_eq (by linarith)]
  have hp : ∀ k : ℕ, r₁ ^ k ≤ r₂ ^ k := fun k => pow_le_pow_left₀ hr₁0 h12 k
  linarith [hp 1, hp 2, hp 3, hp 4, hp 5, hp 6, hp 7]

private lemma F9_255_sub_div_le_1152 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (255 - YuQ9.Spec.F9 r) / (1 - r) ≤ 1152 := by
  rw [F9_255_sub_div_eq (by linarith)]
  have hp : ∀ k : ℕ, r ^ k ≤ 1 := fun k => pow_le_one₀ hr0 hr1.le
  linarith [hp 1, hp 2, hp 3, hp 4, hp 5, hp 6, hp 7]

/-- `r ↦ h₂((1 + r) / 2) / (1 - r)` is increasing on `[0, 1)`. -/
private lemma h2_div_one_sub_mono {r₁ r₂ : ℝ} (hr₁0 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    YuQ9.Spec.h2 ((1 + r₁) / 2) / (1 - r₁) ≤ YuQ9.Spec.h2 ((1 + r₂) / 2) / (1 - r₂) := by
  set p₁ : ℝ := (1 - r₁) / 2
  set p₂ : ℝ := (1 - r₂) / 2
  have hp₂_pos : 0 < p₂ := by simp only [p₂]; linarith
  have hp21 : p₂ ≤ p₁ := by simp only [p₁, p₂]; linarith
  have hp₁_lt1 : p₁ < 1 := by simp only [p₁]; linarith
  have heq : ∀ r : ℝ, r ≠ 1 → YuQ9.Spec.h2 ((1 + r) / 2) / (1 - r) =
      (1 / 2) * (h2Real ((1 - r) / 2) / ((1 - r) / 2)) := fun r hr => by
    have h1 : (1 + r) / 2 = 1 - (1 - r) / 2 := by ring
    have hne : (1 - r : ℝ) ≠ 0 := sub_ne_zero.mpr hr.symm
    rw [h1, h2_one_sub]; change h2Real ((1 - r) / 2) / (1 - r) = _
    field_simp [hne]
  rw [heq r₁ (by linarith), heq r₂ (by linarith)]
  have hanti : h2Real p₁ / p₁ ≤ h2Real p₂ / p₂ := by
    have hderiv : ∀ x ∈ Set.Icc p₂ p₁,
        HasDerivAt (fun t : ℝ => -(h2Real t / t)) (-(Real.log (1 - x) / x ^ 2)) x := by
      intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le hp₂_pos hx.1
      have hx1 : x < 1 := lt_of_le_of_lt hx.2 hp₁_lt1
      have h1mx : 0 < 1 - x := by linarith
      have hd := ((hasDerivAt_h2Real hx0 hx1).div (hasDerivAt_id x) hx0.ne').neg
      refine hd.congr_deriv ?_
      simp only [id_eq]
      rw [Real.log_div h1mx.ne' hx0.ne']
      unfold h2Real
      field_simp [hx0.ne']; ring
    have hle := le_of_hasDerivAt_nonneg hp21
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => hderiv x ⟨hx.1.le, hx.2.le⟩)
      (fun x hx => by
        have hx0 : 0 < x := lt_of_lt_of_le hp₂_pos hx.1.le
        have hx1 : x < 1 := lt_of_le_of_lt hx.2.le hp₁_lt1
        have hlog : Real.log (1 - x) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
        have hdiv : Real.log (1 - x) / x ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog (sq_nonneg x)
        linarith)
    linarith
  simp only [p₁, p₂] at hanti
  linarith

/-- Parseval quadratic lower bound: for balanced Boolean `g` with `W_1(g) ≤ W` and `0 ≤ ρ ≤ 1`,
`E[(1 - |T_ρ g|)(1 + |T_ρ g| - ρ²)] ≥ (1 - ρ)(1 + ρ - W ρ²)`. -/
private lemma E_quad_parseval_ge {N : ℕ} {g : (Fin N → Bool) → ℝ} {W ρ : ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g)
    (hW1 : QStab.W1 g ≤ W) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (1 - ρ) * (1 + ρ - W * ρ ^ 2) ≤
      QStab.E (fun x => (1 - |QStab.T ρ g x|) * (1 + |QStab.T ρ g x| - ρ ^ 2)) := by
  have hEg : QStab.E g = 0 := (YuQ9.Bridge.isBalanced_iff_qstab g).mp hbal
  have hpt : ∀ x : Fin N → Bool,
      g x * QStab.T ρ g x ≤ |QStab.T ρ g x| := fun x => by
    have habs_g : |g x| = 1 := by rcases hB x with h | h <;> rw [h] <;> norm_num
    calc g x * QStab.T ρ g x ≤ |g x * QStab.T ρ g x| := le_abs_self _
      _ = |g x| * |QStab.T ρ g x| := abs_mul _ _
      _ = |QStab.T ρ g x| := by rw [habs_g, one_mul]
  have hdiff_le : QStab.E (fun x => |QStab.T ρ g x| ^ 2 - ρ ^ 2 * |QStab.T ρ g x|) ≤
      QStab.E (fun x => QStab.T ρ g x ^ 2 - ρ ^ 2 * (g x * QStab.T ρ g x)) := by
    refine QStab.E_mono fun x => ?_
    rw [sq_abs]
    have := mul_le_mul_of_nonneg_left (hpt x) (sq_nonneg ρ)
    linarith
  have hpl1 : QStab.E (fun x => QStab.T ρ g x ^ 2) =
      ∑ S : Finset (Fin N), ρ ^ (2 * S.card) * QStab.fc g S ^ 2 := by
    have h := QStab.plancherel (QStab.T ρ g) (QStab.T ρ g)
    simp only [sq] at h ⊢; rw [h]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [QStab.fc_T, two_mul, pow_add]; ring
  have hpl2 : QStab.E (fun x => g x * QStab.T ρ g x) =
      ∑ S : Finset (Fin N), ρ ^ S.card * QStab.fc g S ^ 2 := by
    rw [QStab.plancherel]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [QStab.fc_T]; ring
  have hparseval_le : QStab.E (fun x => QStab.T ρ g x ^ 2 - ρ ^ 2 * (g x * QStab.T ρ g x)) ≤
      ρ ^ 2 * (1 - ρ) * QStab.W1 g := by
    have hsub : (fun x => QStab.T ρ g x ^ 2 - ρ ^ 2 * (g x * QStab.T ρ g x)) =
        fun x => QStab.T ρ g x ^ 2 + (-(ρ ^ 2)) * (g x * QStab.T ρ g x) := funext fun _ => by ring
    rw [hsub, QStab.E_add, QStab.E_smul, hpl1, hpl2]
    have hcomb : (∑ S : Finset (Fin N), ρ ^ (2 * S.card) * QStab.fc g S ^ 2) +
        -(ρ ^ 2) * ∑ S : Finset (Fin N), ρ ^ S.card * QStab.fc g S ^ 2 =
        ∑ S : Finset (Fin N), (ρ ^ (2 * S.card) - ρ ^ (S.card + 2)) * QStab.fc g S ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => by rw [pow_add]; ring
    rw [hcomb]
    let singles : Finset (Finset (Fin N)) :=
      Finset.univ.image (fun i : Fin N => ({i} : Finset (Fin N)))
    have hsing_val : ∑ S ∈ singles, (ρ ^ (2 * S.card) - ρ ^ (S.card + 2)) * QStab.fc g S ^ 2 =
        ρ ^ 2 * (1 - ρ) * QStab.W1 g := by
      unfold singles QStab.W1
      rw [Finset.sum_image (fun i _ j _ hij => Finset.singleton_injective hij), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.card_singleton]; ring
    have hsplit := Finset.sum_sdiff (s₁ := singles) (s₂ := Finset.univ)
      (f := fun S : Finset (Fin N) => (ρ ^ (2 * S.card) - ρ ^ (S.card + 2)) * QStab.fc g S ^ 2)
      (Finset.subset_univ _)
    have hrest_nonpos : ∑ S ∈ Finset.univ \ singles,
        (ρ ^ (2 * S.card) - ρ ^ (S.card + 2)) * QStab.fc g S ^ 2 ≤ 0 := by
      refine Finset.sum_nonpos fun S hS => ?_
      have hnot : S ∉ singles := (Finset.mem_sdiff.mp hS).2
      have hne1 : S.card ≠ 1 := fun h1 => by
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        exact hnot (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · rw [Finset.card_eq_zero.mp h0, QStab.fc_empty, hEg]; norm_num
      · have hge2 : 2 ≤ S.card := by omega
        have hpow : ρ ^ (2 * S.card) ≤ ρ ^ (S.card + 2) :=
          pow_le_pow_of_le_one hρ0 hρ1 (by omega)
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hW_le : ρ ^ 2 * (1 - ρ) * QStab.W1 g ≤ ρ ^ 2 * (1 - ρ) * W :=
    mul_le_mul_of_nonneg_left hW1 (by nlinarith [sq_nonneg ρ])
  have hrew : (fun x => (1 - |QStab.T ρ g x|) * (1 + |QStab.T ρ g x| - ρ ^ 2)) =
      fun x => (1 - ρ ^ 2) + (-1 : ℝ) * (|QStab.T ρ g x| ^ 2 - ρ ^ 2 * |QStab.T ρ g x|) := by
    funext x; ring
  rw [hrew, QStab.E_add, QStab.E_const, QStab.E_smul]
  nlinarith

/-- Master Courtade–Kumar rearrangement: if `Φ(u) ≤ Δν` for all `u ∈ [0, 1]` and the right-hand
margin is strictly positive, then `E[F₉(T_ρ g)] < F₉(ρ)`. -/
private lemma ck_master_lt {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ c2 c3 Δν : ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g)
    (hW1 : QStab.W1 g ≤ 29 / 32)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1, phiR c2 c3 (ρ ^ 2) u ≤ Δν)
    (hmargin : 0 < c2 * (1 + ρ - (29 / 32) * ρ ^ 2) +
        c3 * YuQ9.Spec.h2 ((1 + ρ) / 2) / (1 - ρ) -
        Δν / (1 - ρ) - (255 - YuQ9.Spec.F9 ρ) / (1 - ρ)) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ := by
  have hbd : YuQ9.Spec.IsBounded g := YuQ9.Bridge.isBounded_of_isBoolean hB
  have hρ_abs : |ρ| = ρ := abs_of_pos hρ0
  have hck := YuQ9.yuBalancedCKBounded N g ρ hbal hbd (by rw [hρ_abs]; exact hρ1.le)
  rw [hρ_abs, YuQ9.Bridge.expect_eq_qstab] at hck
  have hck' : YuQ9.Spec.h2 ((1 + ρ) / 2) ≤
      QStab.E (fun x => YuQ9.Spec.h2 ((1 + |QStab.T ρ g x|) / 2)) := by
    refine le_trans hck (le_of_eq ?_)
    congr 1; funext x; exact (h2_half_abs _).symm
  have hquad := E_quad_parseval_ge hbal hB hW1 hρ0.le hρ1.le
  have hE_phi : QStab.E (fun x => phiR c2 c3 (ρ ^ 2) |QStab.T ρ g x|) ≤ Δν := by
    calc QStab.E (fun x => phiR c2 c3 (ρ ^ 2) |QStab.T ρ g x|)
        ≤ QStab.E (fun _ => Δν) := QStab.E_mono fun x =>
          hpt |QStab.T ρ g x| ⟨abs_nonneg _, QStab.abs_T_le_one (by rw [hρ_abs]; exact hρ1.le) hbd x⟩
      _ = Δν := QStab.E_const Δν
  have hE_phi_expand : QStab.E (fun x => phiR c2 c3 (ρ ^ 2) |QStab.T ρ g x|) =
      c2 * QStab.E (fun x => (1 - |QStab.T ρ g x|) * (1 + |QStab.T ρ g x| - ρ ^ 2)) +
      c3 * QStab.E (fun x => YuQ9.Spec.h2 ((1 + |QStab.T ρ g x|) / 2)) -
      (255 - QStab.E (fun x => YuQ9.Spec.F9 (QStab.T ρ g x))) := by
    have hrew : (fun x => phiR c2 c3 (ρ ^ 2) |QStab.T ρ g x|) =
        fun x => c2 * ((1 - |QStab.T ρ g x|) * (1 + |QStab.T ρ g x| - ρ ^ 2)) +
                 c3 * YuQ9.Spec.h2 ((1 + |QStab.T ρ g x|) / 2) +
                 ((-255 : ℝ) + YuQ9.Spec.F9 (QStab.T ρ g x)) := by
      funext x; unfold phiR; rw [F9_abs]; ring
    rw [hrew, QStab.E_add, QStab.E_add, QStab.E_add, QStab.E_smul, QStab.E_smul, QStab.E_const]
    ring
  rw [hE_phi_expand] at hE_phi
  have h1mρ_pos : 0 < 1 - ρ := by linarith
  have hmul := mul_pos hmargin h1mρ_pos
  have hmul_eq : (c2 * (1 + ρ - (29 / 32) * ρ ^ 2) +
      c3 * YuQ9.Spec.h2 ((1 + ρ) / 2) / (1 - ρ) -
      Δν / (1 - ρ) - (255 - YuQ9.Spec.F9 ρ) / (1 - ρ)) * (1 - ρ) =
      c2 * ((1 - ρ) * (1 + ρ - (29 / 32) * ρ ^ 2)) +
      c3 * YuQ9.Spec.h2 ((1 + ρ) / 2) - Δν - (255 - YuQ9.Spec.F9 ρ) := by
    field_simp [h1mρ_pos.ne']
  rw [hmul_eq] at hmul
  have hc2_ineq := mul_le_mul_of_nonneg_left hquad hc2
  have hc3_ineq := mul_le_mul_of_nonneg_left hck' hc3
  rw [YuQ9.Bridge.expect_eq_qstab]
  change QStab.E (fun x => YuQ9.Spec.F9 (QStab.T ρ g x)) < YuQ9.Spec.F9 ρ
  linarith

/-! ## 4. Analytic Tail `ρ ∈ [9999/10000, 1)` -/

private lemma F9_taylor_lb {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 100) :
    1152 * η - 2880 * η ^ 2 ≤ 255 - YuQ9.Spec.F9 (1 - η) := by
  have hid : (255 - YuQ9.Spec.F9 (1 - η)) - (1152 * η - 2880 * η ^ 2) =
      η ^ 2 * (576 + 2688 * η - 2016 * η ^ 2 + 1008 * η ^ 3 -
        336 * η ^ 4 + 72 * η ^ 5 - 9 * η ^ 6) := by
    unfold YuQ9.Spec.F9; ring
  have h2 : η ^ 2 ≤ 1 / 10000 := by nlinarith
  have h3 : 0 ≤ η ^ 3 := pow_nonneg h0 3
  have h4 : η ^ 4 ≤ 1 / 10000 := by nlinarith [pow_nonneg h0 2]
  have h5 : 0 ≤ η ^ 5 := pow_nonneg h0 5
  have h6 : η ^ 6 ≤ 1 / 10000 := by nlinarith [pow_nonneg h0 4]
  have hinner : 0 ≤ 576 + 2688 * η - 2016 * η ^ 2 + 1008 * η ^ 3 -
      336 * η ^ 4 + 72 * η ^ 5 - 9 * η ^ 6 := by linarith
  have hprod : 0 ≤ η ^ 2 * (576 + 2688 * η - 2016 * η ^ 2 + 1008 * η ^ 3 -
      336 * η ^ 4 + 72 * η ^ 5 - 9 * η ^ 6) := mul_nonneg (sq_nonneg η) hinner
  linarith

private lemma h2_le_linear_log {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) :
    YuQ9.Spec.h2 (η / 2) ≤ (η / 2) * (Real.log (2 / η) + 1) := by
  set p : ℝ := η / 2
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by simp only [p]; linarith
  have h1mp : 0 < 1 - p := by linarith
  have hinv_log : Real.log ((1 - p)⁻¹) ≤ (1 - p)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1mp)
  rw [Real.log_inv] at hinv_log
  have hterm2 : -(1 - p) * Real.log (1 - p) ≤ p := by
    have hmul := mul_le_mul_of_nonneg_left hinv_log h1mp.le
    have hlhs : (1 - p) * -Real.log (1 - p) = -(1 - p) * Real.log (1 - p) := by ring
    have hrhs : (1 - p) * ((1 - p)⁻¹ - 1) = p := by field_simp [h1mp.ne']; ring
    linarith
  have hterm1 : -p * Real.log p = p * Real.log (2 / η) := by
    have h2 : 2 / η = p⁻¹ := by simp only [p]; field_simp [h0.ne']
    rw [h2, Real.log_inv]; ring
  unfold YuQ9.Spec.h2
  change -(p * Real.log p + (1 - p) * Real.log (1 - p)) ≤ p * (Real.log (2 / η) + 1)
  linarith

private lemma h2_ge_linear_log {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    (ε / 2) * Real.log (2 / ε) ≤ YuQ9.Spec.h2 ((1 + (1 - ε)) / 2) := by
  have hsym : (1 + (1 - ε)) / 2 = 1 - ε / 2 := by ring
  rw [hsym, h2_one_sub]
  unfold YuQ9.Spec.h2
  have hlog_np : Real.log (1 - ε / 2) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hterm2 : 0 ≤ -(1 - ε / 2) * Real.log (1 - ε / 2) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) hlog_np
  have hterm1 : -(ε / 2) * Real.log (ε / 2) = (ε / 2) * Real.log (2 / ε) := by
    have h2 : 2 / ε = (ε / 2)⁻¹ := by field_simp [h0.ne']
    rw [h2, Real.log_inv]; ring
  linarith

private lemma log_opt_bound {c3 α η : ℝ} (hc3 : 0 < c3) (hη : 0 < η) :
    (c3 / 2) * η * (Real.log (2 / η) + 1) - α * η ≤ c3 * Real.exp (-2 * α / c3) := by
  set ηs : ℝ := 2 * Real.exp (-2 * α / c3)
  have hηs : 0 < ηs := by positivity
  have hle := Real.log_le_sub_one_of_pos (div_pos hηs hη)
  have hlog_eq : Real.log (ηs / η) = Real.log (2 / η) - 2 * α / c3 := by
    have hsplit : ηs / η = (2 / η) * Real.exp (-2 * α / c3) := by simp only [ηs]; ring
    rw [hsplit, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [hlog_eq] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ (c3 / 2) * η)
  have hlhs : (c3 / 2) * η * (Real.log (2 / η) - 2 * α / c3) =
      (c3 / 2) * η * (Real.log (2 / η) + 1) - α * η - (c3 / 2) * η := by
    field_simp [hc3.ne']; ring
  have hrhs : (c3 / 2) * η * (ηs / η - 1) = c3 * Real.exp (-2 * α / c3) - (c3 / 2) * η := by
    simp only [ηs]; field_simp [hη.ne']
  linarith

private lemma tail_body_nonpos :
    ∀ u ∈ Set.Icc (0 : ℝ) (99 / 100),
      phiR 780 (650 / Real.log 20000) ((9999 / 10000 : ℝ) ^ 2) u ≤ 0 := by
  have hok := checkTailBody_ok
  unfold checkTailBody at hok
  rw [B.withStrict_eq, B.withStrict_eq, B.withStrict_eq] at hok
  have hc3 : Bmem c3MaxB (650 / Real.log 20000) := by
    unfold c3MaxB
    exact Bmem_div (by simpa using Bmem_ofInt 650) (Bmem_log (by simpa using Bmem_ofInt 20000))
  have hc3_nn : 0 ≤ 650 / Real.log 20000 :=
    div_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have hrl2 : Bmem (B.sq (B.ofRat 9999 10000)) ((9999 / 10000 : ℝ) ^ 2) :=
    Bmem_sq (by simpa using Bmem_ofRat 9999 10000)
  have h := checkPhiTree_sound (by simpa using Bmem_ofInt 780) hc3 hc3_nn hrl2 Bmem_zero
    tailBodyTree 0 99 100 (by decide) (by decide) hok
  intro u hu
  exact h u ⟨by simpa using hu.1, by simpa using hu.2⟩

private lemma tail_margin_pos :
    0 < 780 * (35 / 32 : ℝ) + 325 -
      (650 / (2 * Real.log 20000)) * ((1 / 20000 : ℝ) ^ ((347 : ℝ) / 6250)) - 1152 := by
  have hok := checkTailMargin_ok
  unfold checkTailMargin at hok
  have hlog : Bmem (B.log (B.ofInt 20000)) (Real.log 20000) :=
    Bmem_log (by simpa using Bmem_ofInt 20000)
  have hnu : Bmem
      (B.mul (B.div (B.ofInt 650) (B.scalePow2 (B.log (B.ofInt 20000)) 1))
             (B.rpow (B.ofRat 1 20000) (B.ofRat 347 6250)))
      ((650 / (2 * Real.log 20000)) * ((1 / 20000 : ℝ) ^ ((347 : ℝ) / 6250))) :=
    Bmem_mul (Bmem_div (by simpa using Bmem_ofInt 650) (Bmem_scaleTwo hlog))
      (Bmem_rpow (by simpa using Bmem_ofRat 1 20000) (by simpa using Bmem_ofRat 347 6250))
  have hconst : Bmem (B.ofRat 27300 32) (780 * (35 / 32 : ℝ)) := by
    have he : (27300 : ℝ) / 32 = 780 * (35 / 32 : ℝ) := by norm_num
    rw [← he]; simpa using Bmem_ofRat 27300 32
  have hm := Bmem_sub (Bmem_sub (Bmem_add hconst (by simpa using Bmem_ofInt 325)) hnu)
    (by simpa using Bmem_ofInt 1152)
  exact B.pos_sound hok hm

/-- Analytic tail of Claim 5b: `ρ ∈ [9999/10000, 1)` and `W_1(g) ≤ 29/32`. -/
theorem claim5b_tail {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g)
    (hW1 : QStab.W1 g ≤ 29 / 32)
    {ρ : ℝ} (hρ_lo : 9999 / 10000 ≤ ρ) (hρ_hi : ρ < 1) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ := by
  set ε : ℝ := 1 - ρ
  have hε0 : 0 < ε := by simp only [ε]; linarith
  have hε_le : ε ≤ 1 / 10000 := by simp only [ε]; linarith
  have h2ε_ge : (20000 : ℝ) ≤ 2 / ε := by
    rw [le_div_iff₀ hε0]; linarith
  have hlog20000_pos : 0 < Real.log 20000 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 20000 ≤ Real.log (2 / ε) := Real.log_le_log (by norm_num) h2ε_ge
  have hlog_pos : 0 < Real.log (2 / ε) := lt_of_lt_of_le hlog20000_pos hlog_ge
  set c2 : ℝ := 780
  set A : ℝ := 650
  set c3 : ℝ := A / Real.log (2 / ε)
  have hc3_pos : 0 < c3 := div_pos (by norm_num) hlog_pos
  have hc3_le : c3 ≤ 650 / Real.log 20000 :=
    div_le_div_of_nonneg_left (by norm_num) hlog20000_pos hlog_ge
  set α : ℝ := 85761 / 250
  set Δν : ℝ := c3 * Real.exp (-2 * α / c3)
  have hΔν_pos : 0 < Δν := by positivity
  -- Step 1: Pointwise bound `phiR c2 c3 (ρ^2) u ≤ Δν` for all `u ∈ [0, 1]`.
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1, phiR c2 c3 (ρ ^ 2) u ≤ Δν := by
    intro u hu
    rcases le_total u (99 / 100) with hbody | htail
    · have hbody_le := tail_body_nonpos u ⟨hu.1, hbody⟩
      have hρ2_ge : (9999 / 10000 : ℝ) ^ 2 ≤ ρ ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hρ_lo 2
      have hh2_nn : 0 ≤ YuQ9.Spec.h2 ((1 + u) / 2) := by
        change 0 ≤ h2Real ((1 + u) / 2)
        rw [← h2Real_one]
        exact antitoneOn_h2Real ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by norm_num, le_rfl⟩
          (by linarith [hu.2])
      have hmono : phiR c2 c3 (ρ ^ 2) u ≤
          phiR 780 (650 / Real.log 20000) ((9999 / 10000 : ℝ) ^ 2) u := by
        unfold phiR
        have ht1 : c2 * (1 - u) * (1 + u - ρ ^ 2) ≤
            780 * (1 - u) * (1 + u - (9999 / 10000 : ℝ) ^ 2) := by
          have : 0 ≤ 780 * (1 - u) := by linarith [hu.2]
          nlinarith
        have ht2 : c3 * YuQ9.Spec.h2 ((1 + u) / 2) ≤
            (650 / Real.log 20000) * YuQ9.Spec.h2 ((1 + u) / 2) :=
          mul_le_mul_of_nonneg_right hc3_le hh2_nn
        linarith
      linarith
    · set η : ℝ := 1 - u
      have hη0 : 0 ≤ η := by simp only [η]; linarith [hu.2]
      have hη1 : η ≤ 1 / 100 := by simp only [η]; linarith
      rcases hη0.eq_or_lt with hη_zero | hη_pos
      · have hu1 : u = 1 := by linarith
        rw [hu1]; unfold phiR
        have hh1 : YuQ9.Spec.h2 ((1 + 1 : ℝ) / 2) = 0 := by
          norm_num [YuQ9.Spec.h2]
        have hF1 : YuQ9.Spec.F9 1 = 255 := by norm_num [YuQ9.Spec.F9]
        rw [hh1, hF1]; linarith
      · have hu_eq : u = 1 - η := by simp only [η]; ring
        have hF9_lb := F9_taylor_lb hη0 hη1
        rw [← hu_eq] at hF9_lb
        have hquad_ub : (1 - u) * (1 + u - ρ ^ 2) ≤ η * (1 + 2 / 10000) := by
          have hρ2 : 1 - 2 / 10000 ≤ ρ ^ 2 := by nlinarith
          have : (1 - u) * (1 + u - ρ ^ 2) = η * (2 - η - ρ ^ 2) := by rw [hu_eq]; ring
          rw [this]
          nlinarith
        have hh2_ub : YuQ9.Spec.h2 ((1 + u) / 2) ≤ (η / 2) * (Real.log (2 / η) + 1) := by
          have hsym : (1 + u) / 2 = 1 - η / 2 := by rw [hu_eq]; ring
          rw [hsym, h2_one_sub]
          exact h2_le_linear_log hη_pos (by linarith)
        have hlin : phiR c2 c3 (ρ ^ 2) u ≤
            (c3 / 2) * η * (Real.log (2 / η) + 1) - α * η := by
          unfold phiR
          have h1 : c2 * (1 - u) * (1 + u - ρ ^ 2) ≤ c2 * (η * (1 + 2 / 10000)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hquad_ub (by norm_num)
          have h2 : c3 * YuQ9.Spec.h2 ((1 + u) / 2) ≤ (c3 / 2) * η * (Real.log (2 / η) + 1) := by
            have := mul_le_mul_of_nonneg_left hh2_ub hc3_pos.le
            linarith
          have hη2 : η ^ 2 ≤ (1 / 100) * η := by nlinarith
          have hα : α * η ≤ 1152 * η - 2880 * η ^ 2 - c2 * (η * (1 + 2 / 10000)) := by
            simp only [α, c2]; nlinarith
          linarith
        exact hlin.trans (log_opt_bound hc3_pos hη_pos)
  -- Step 2: Bound `Δν / ε` and each term in the master margin.
  have hΔν_div : Δν / ε ≤ (650 / (2 * Real.log 20000)) * ((1 / 20000 : ℝ) ^ ((347 : ℝ) / 6250)) := by
    set γ : ℝ := 6597 / 6250
    have hexp_arg : -2 * α / c3 = γ * Real.log (ε / 2) := by
      have hlog_neg : Real.log (ε / 2) = -Real.log (2 / ε) := by
        have h : ε / 2 = (2 / ε)⁻¹ := by field_simp [hε0.ne']
        rw [h, Real.log_inv]
      rw [hlog_neg]
      simp only [c3, α, A, γ]
      field_simp [hlog_pos.ne']; ring
    have hexp_eq : Real.exp (-2 * α / c3) = (ε / 2) ^ γ := by
      rw [hexp_arg, Real.rpow_def_of_pos (by positivity), mul_comm]
    have hsplit : Δν / ε = (650 / (2 * Real.log (2 / ε))) * ((ε / 2) ^ ((347 : ℝ) / 6250)) := by
      have hpow : (ε / 2) ^ γ = (ε / 2) * (ε / 2) ^ ((347 : ℝ) / 6250) := by
        have hγ : γ = 1 + 347 / 6250 := by simp only [γ]; norm_num
        rw [hγ, Real.rpow_add (by positivity), Real.rpow_one]
      simp only [Δν, hexp_eq, hpow, c3, A]
      field_simp [hε0.ne', hlog_pos.ne']
    rw [hsplit]
    have hf1 : 650 / (2 * Real.log (2 / ε)) ≤ 650 / (2 * Real.log 20000) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have hf2 : (ε / 2) ^ ((347 : ℝ) / 6250) ≤ (1 / 20000 : ℝ) ^ ((347 : ℝ) / 6250) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    exact mul_le_mul hf1 hf2 (Real.rpow_nonneg (by positivity) _) (by positivity)
  have hck_term : 325 ≤ c3 * YuQ9.Spec.h2 ((1 + ρ) / 2) / (1 - ρ) := by
    have hlb := h2_ge_linear_log hε0 (by linarith)
    have h1mε : 1 - ε = ρ := by simp only [ε]; ring
    rw [h1mε] at hlb
    have hmul := mul_le_mul_of_nonneg_left hlb hc3_pos.le
    have hdiv := div_le_div_of_nonneg_right hmul hε0.le
    have hlhs : c3 * (ε / 2 * Real.log (2 / ε)) / ε = 325 := by
      simp only [c3, A]; field_simp [hε0.ne', hlog_pos.ne']; ring
    linarith
  have hquad_term : 780 * (35 / 32 : ℝ) ≤ c2 * (1 + ρ - (29 / 32) * ρ ^ 2) := by
    simp only [c2]; nlinarith
  have hF9_term : (255 - YuQ9.Spec.F9 ρ) / (1 - ρ) ≤ 1152 :=
    F9_255_sub_div_le_1152 (by linarith) hρ_hi
  refine ck_master_lt hbal hB hW1 (by linarith) hρ_hi (by norm_num) hc3_pos.le hpt ?_
  have hm := tail_margin_pos
  change 0 < c2 * (1 + ρ - 29 / 32 * ρ ^ 2) + c3 * YuQ9.Spec.h2 ((1 + ρ) / 2) / ε -
    Δν / ε - (255 - YuQ9.Spec.F9 ρ) / ε
  linarith

/-! ## 5. Discrete Band `ρ ∈ [99/100, 9999/10000]` (10 Contiguous Intervals) -/

private lemma claim5b_box (k : Fin 10) {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g)
    (hW1 : QStab.W1 g ≤ 29 / 32)
    {ρ : ℝ}
    (hρ_lo : ((ckBoxes k).rlNum : ℝ) / ((ckBoxes k).rDen : ℝ) ≤ ρ)
    (hρ_hi : ρ ≤ ((ckBoxes k).rhNum : ℝ) / ((ckBoxes k).rDen : ℝ)) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ := by
  set bx := ckBoxes k
  have hok := checkCKBoxes_ok k
  change checkCKBox bx = true at hok
  unfold checkCKBox at hok
  rw [B.withStrict_eq, B.withStrict_eq, B.withStrict_eq, B.withStrict_eq,
      B.withStrict_eq, B.withStrict_eq, B.withStrict_eq] at hok
  obtain ⟨hokBody, hokRest⟩ := band_eq_true_iff.mp hok
  obtain ⟨hokTiny, hokMargin⟩ := band_eq_true_iff.mp hokRest
  have hbox_props : 99 / 100 ≤ (bx.rlNum : ℝ) / (bx.rDen : ℝ) ∧
      (bx.rhNum : ℝ) / (bx.rDen : ℝ) < 1 ∧
      0 < bx.rDen ∧ 0 < bx.c2Den ∧ 0 < bx.c3Den := by
    fin_cases k <;> norm_num [bx, ckBoxes]
  set rl : ℝ := (bx.rlNum : ℝ) / (bx.rDen : ℝ)
  set rh : ℝ := (bx.rhNum : ℝ) / (bx.rDen : ℝ)
  set c2 : ℝ := (bx.c2Num : ℝ) / (bx.c2Den : ℝ)
  set c3 : ℝ := (bx.c3Num : ℝ) / (bx.c3Den : ℝ)
  set cap : ℝ := (bx.capNum : ℝ) / 1000000
  have hrl_lo : 99 / 100 ≤ rl := hbox_props.1
  have hrh_lt1 : rh < 1 := hbox_props.2.1
  have hc2_nn : 0 ≤ c2 := by positivity
  have hc3_nn : 0 ≤ c3 := by positivity
  have hcap_nn : 0 ≤ cap := by positivity
  have hrlB : Bmem (B.ofRat (Int.ofNat bx.rlNum) bx.rDen) rl := by
    simpa [rl] using Bmem_ofRat (Int.ofNat bx.rlNum) bx.rDen
  have hrhB : Bmem (B.ofRat (Int.ofNat bx.rhNum) bx.rDen) rh := by
    simpa [rh] using Bmem_ofRat (Int.ofNat bx.rhNum) bx.rDen
  have hrl2B : Bmem (B.sq (B.ofRat (Int.ofNat bx.rlNum) bx.rDen)) (rl ^ 2) := Bmem_sq hrlB
  have hrh2B : Bmem (B.sq (B.ofRat (Int.ofNat bx.rhNum) bx.rDen)) (rh ^ 2) := Bmem_sq hrhB
  have hc2B : Bmem (B.ofRat (Int.ofNat bx.c2Num) bx.c2Den) c2 := by
    simpa [c2] using Bmem_ofRat (Int.ofNat bx.c2Num) bx.c2Den
  have hc3B : Bmem (B.ofRat (Int.ofNat bx.c3Num) bx.c3Den) c3 := by
    simpa [c3] using Bmem_ofRat (Int.ofNat bx.c3Num) bx.c3Den
  have hcapB : Bmem (B.ofRat (Int.ofNat bx.capNum) 1000000) cap := by
    simpa [cap] using Bmem_ofRat (Int.ofNat bx.capNum) 1000000
  -- Step 1: Pointwise bound `phiR c2 c3 (ρ^2) u ≤ cap` on `[0, 1]`.
  have hbody := checkPhiTree_sound hc2B hc3B hc3_nn hrl2B hcapB
    bx.tree 0 99999999 100000000 (by decide) (by decide) hokBody
  have htiny_le : c2 * ((1 / 100000000 : ℝ) * (2 - rl ^ 2)) +
      c3 * YuQ9.Spec.h2 ((1 / 100000000 : ℝ) / 2) ≤ cap := by
    have hetaB : Bmem (B.ofRat 1 100000000) (1 / 100000000 : ℝ) := by
      simpa using Bmem_ofRat 1 100000000
    have htinyB : Bmem _ (c2 * ((1 / 100000000 : ℝ) * (2 - rl ^ 2)) +
        c3 * YuQ9.Spec.h2 ((1 / 100000000 : ℝ) / 2)) :=
      Bmem_add (Bmem_mul hc2B (Bmem_mul hetaB (Bmem_sub Bmem_two hrl2B)))
        (Bmem_mul hc3B (Bmem_h2Ball (Bmem_scaleHalf hetaB)))
    exact B.le_sound hokTiny htinyB hcapB
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1, phiR c2 c3 (ρ ^ 2) u ≤ cap := by
    intro u hu
    have hρ2_ge : rl ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by linarith) hρ_lo 2
    have hmono_r : phiR c2 c3 (ρ ^ 2) u ≤ phiR c2 c3 (rl ^ 2) u := by
      unfold phiR
      have hc2u : 0 ≤ c2 * (1 - u) := mul_nonneg hc2_nn (by linarith [hu.2])
      nlinarith only [hc2u, hρ2_ge]
    refine hmono_r.trans ?_
    rcases le_total u ((99999999 : ℝ) / 100000000) with hle | hge
    · exact hbody u ⟨by simpa using hu.1, hle⟩
    · set η : ℝ := 1 - u
      have hη0 : 0 ≤ η := by simp only [η]; linarith [hu.2]
      have hη_le : η ≤ 1 / 100000000 := by simp only [η]; linarith
      have hquad : (1 - u) * (1 + u - rl ^ 2) ≤ (1 / 100000000 : ℝ) * (2 - rl ^ 2) := by
        have h1 : 1 + u - rl ^ 2 ≤ 2 - rl ^ 2 := by linarith [hu.2]
        have h2 : 0 ≤ 2 - rl ^ 2 := by nlinarith only [hrl_lo, hρ_lo, hρ_hi, hrh_lt1]
        calc (1 - u) * (1 + u - rl ^ 2) ≤ (1 - u) * (2 - rl ^ 2) :=
              mul_le_mul_of_nonneg_left h1 hη0
          _ ≤ (1 / 100000000 : ℝ) * (2 - rl ^ 2) := mul_le_mul_of_nonneg_right hη_le h2
      have hh2 : YuQ9.Spec.h2 ((1 + u) / 2) ≤ YuQ9.Spec.h2 ((1 / 100000000 : ℝ) / 2) := by
        have hsym : (1 + u) / 2 = 1 - η / 2 := by simp only [η]; ring
        rw [hsym, h2_one_sub]
        exact monotoneOn_h2Real ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ (by linarith)
      have hF9 : 0 ≤ 255 - YuQ9.Spec.F9 u := by linarith [F9_le_255 hu.1 hu.2]
      unfold phiR
      have h1 := mul_le_mul_of_nonneg_left hquad hc2_nn
      have h2 := mul_le_mul_of_nonneg_left hh2 hc3_nn
      linarith
  -- Step 2: Strictly positive master margin from `hokMargin` + monotonicity on `[rl, rh]`.
  have hmargin_box : 0 < c2 * (1 + rh - (29 / 32) * rh ^ 2) +
      c3 * (YuQ9.Spec.h2 ((1 + rl) / 2) / (1 - rl)) -
      cap / (1 - rh) - (255 - YuQ9.Spec.F9 rh) / (1 - rh) := by
    have hwB : Bmem (B.ofRat 29 32) (29 / 32 : ℝ) := by simpa using Bmem_ofRat 29 32
    have h1 : Bmem (B.mul (B.ofRat (Int.ofNat bx.c2Num) bx.c2Den)
        (B.sub (B.add B.one (B.ofRat (Int.ofNat bx.rhNum) bx.rDen))
          (B.mul (B.ofRat 29 32) (B.sq (B.ofRat (Int.ofNat bx.rhNum) bx.rDen)))))
        (c2 * (1 + rh - (29 / 32) * rh ^ 2)) :=
      Bmem_mul hc2B (Bmem_sub (Bmem_add Bmem_one hrhB) (Bmem_mul hwB hrh2B))
    have h2 : Bmem (B.mul (B.ofRat (Int.ofNat bx.c3Num) bx.c3Den)
        (B.div (B.h2Ball (B.scalePow2 (B.add B.one (B.ofRat (Int.ofNat bx.rlNum) bx.rDen)) (-1)))
          (B.sub B.one (B.ofRat (Int.ofNat bx.rlNum) bx.rDen))))
        (c3 * (YuQ9.Spec.h2 ((1 + rl) / 2) / (1 - rl))) :=
      Bmem_mul hc3B (Bmem_div (Bmem_h2Ball (Bmem_scaleHalf (Bmem_add Bmem_one hrlB)))
        (Bmem_sub Bmem_one hrlB))
    have h3 : Bmem (B.div (B.ofRat (Int.ofNat bx.capNum) 1000000)
        (B.sub B.one (B.ofRat (Int.ofNat bx.rhNum) bx.rDen))) (cap / (1 - rh)) :=
      Bmem_div hcapB (Bmem_sub Bmem_one hrhB)
    have h4 : Bmem (B.div (B.sub (B.ofInt 255) (F9B (B.ofRat (Int.ofNat bx.rhNum) bx.rDen)))
        (B.sub B.one (B.ofRat (Int.ofNat bx.rhNum) bx.rDen))) ((255 - YuQ9.Spec.F9 rh) / (1 - rh)) :=
      Bmem_div (Bmem_sub (by simpa using Bmem_ofInt 255) (Bmem_F9B hrhB)) (Bmem_sub Bmem_one hrhB)
    exact B.pos_sound hokMargin (Bmem_sub (Bmem_sub (Bmem_add h1 h2) h3) h4)
  have hm_quad : 1 + rh - (29 / 32) * rh ^ 2 ≤ 1 + ρ - (29 / 32) * ρ ^ 2 := by
    have hfac : (1 + ρ - (29 / 32) * ρ ^ 2) - (1 + rh - (29 / 32) * rh ^ 2) =
        (rh - ρ) * ((29 / 32) * (ρ + rh) - 1) := by ring
    nlinarith only [hfac, hrl_lo, hρ_lo, hρ_hi]
  have hm_h2 := h2_div_one_sub_mono (by linarith) hρ_lo (lt_of_le_of_lt hρ_hi hrh_lt1)
  have hm_cap : cap / (1 - ρ) ≤ cap / (1 - rh) :=
    div_le_div_of_nonneg_left hcap_nn (by linarith) (by linarith)
  have hm_F9 := F9_255_sub_div_mono (by linarith) hρ_hi hrh_lt1
  have hm_c2 := mul_le_mul_of_nonneg_left hm_quad hc2_nn
  have hm_c3 := mul_le_mul_of_nonneg_left hm_h2 hc3_nn
  have hmul_div : c3 * (YuQ9.Spec.h2 ((1 + ρ) / 2) / (1 - ρ)) =
      c3 * YuQ9.Spec.h2 ((1 + ρ) / 2) / (1 - ρ) := by ring
  refine ck_master_lt hbal hB hW1 (by linarith) (lt_of_le_of_lt hρ_hi hrh_lt1) hc2_nn hc3_nn hpt ?_
  linarith

/-- Discrete band of Claim 5b: `ρ ∈ [99/100, 9999/10000]` and `W_1(g) ≤ 29/32`. -/
theorem claim5b_discrete {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g)
    (hW1 : QStab.W1 g ≤ 29 / 32)
    {ρ : ℝ} (hρ_lo : 99 / 100 ≤ ρ) (hρ_hi : ρ ≤ 9999 / 10000) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ := by
  by_cases h0 : ρ ≤ 1981 / 2000
  · exact claim5b_box ⟨0, by decide⟩ hbal hB hW1 (by norm_num [ckBoxes]; linarith) (by norm_num [ckBoxes]; linarith)
  by_cases h1 : ρ ≤ 1983 / 2000
  · exact claim5b_box ⟨1, by decide⟩ hbal hB hW1 (by norm_num [ckBoxes]; linarith) (by norm_num [ckBoxes]; linarith)
  by_cases h2 : ρ ≤ 1986 / 2000
  · exact claim5b_box ⟨2, by decide⟩ hbal hB hW1 (by norm_num [ckBoxes]; linarith) (by norm_num [ckBoxes]; linarith)
  by_cases h3 : ρ ≤ 994 / 1000
  · exact claim5b_box ⟨3, by decide⟩ hbal hB hW1 (by norm_num [ckBoxes]; linarith) (by norm_num [ckBoxes]; linarith)
  by_cases h4 : ρ ≤ 995 / 1000
  · exact claim5b_box ⟨4, by decide⟩ hbal hB hW1 (by norm_num [ckBoxes]; linarith) (by norm_num [ckBoxes]; linarith)
  by_cases h5 : ρ ≤ 1993 / 2000
  · exact claim5b_box ⟨5, by decide⟩ hbal hB hW1 (by norm_num [ckBoxes]; linarith) (by norm_num [ckBoxes]; linarith)
  by_cases h6 : ρ ≤ 1996 / 2000
  · exact claim5b_box ⟨6, by decide⟩ hbal hB hW1 (by norm_num [ckBoxes]; linarith) (by norm_num [ckBoxes]; linarith)
  by_cases h7 : ρ ≤ 999 / 1000
  · exact claim5b_box ⟨7, by decide⟩ hbal hB hW1 (by norm_num [ckBoxes]; linarith) (by norm_num [ckBoxes]; linarith)
  by_cases h8 : ρ ≤ 9996 / 10000
  · exact claim5b_box ⟨8, by decide⟩ hbal hB hW1 (by norm_num [ckBoxes]; linarith) (by norm_num [ckBoxes]; linarith)
  exact claim5b_box ⟨9, by decide⟩ hbal hB hW1 (by norm_num [ckBoxes]; linarith) (by norm_num [ckBoxes]; linarith)

/-! ## 6. Headline Claim 5b Theorems (`ρ ∈ [99/100, 1)` and `[99/100, 1]`) -/

/-- **Proposition 2.5 (Claim 5b, strict, from `W_1(g) ≤ 29/32`)**:
For every balanced Boolean `g : (Fin N → Bool) → ℝ` with `W_1(g) ≤ 29/32` and every `ρ ∈ [99/100, 1)`,
`E[F₉(T_ρ g)] < F₉(ρ)`. -/
theorem claim5b_high_rho_tail_of_W1_le {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g)
    (hW1 : QStab.W1 g ≤ 29 / 32)
    {ρ : ℝ} (hρ_lo : 99 / 100 ≤ ρ) (hρ_hi : ρ < 1) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ := by
  rcases le_or_gt ρ (9999 / 10000) with hle | hgt
  · exact claim5b_discrete hbal hB hW1 hρ_lo hle
  · exact claim5b_tail hbal hB hW1 hgt.le hρ_hi

/-- **Proposition 2.5 (Claim 5b, closed `[99/100, 1]`, from `W_1(g) ≤ 29/32`)**. -/
theorem claim5b_high_rho_tail_of_W1_le_Icc {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g)
    (hW1 : QStab.W1 g ≤ 29 / 32)
    {ρ : ℝ} (hρ_lo : 99 / 100 ≤ ρ) (hρ_hi : ρ ≤ 1) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) ≤ YuQ9.Spec.F9 ρ := by
  rcases hρ_hi.eq_or_lt with rfl | hlt
  · rw [YuQ9.Bridge.expect_eq_qstab]
    have hpt : (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp 1 g x)) = fun _ => YuQ9.Spec.F9 1 := by
      funext x
      rw [YuQ9.Bridge.noiseOp_eq_qstab, QStab.T_one]
      rcases hB x with h | h
      · rw [h]
      · rw [h]; norm_num [YuQ9.Spec.F9]
    rw [hpt, QStab.E_const]
  · exact (claim5b_high_rho_tail_of_W1_le hbal hB hW1 hρ_lo hlt).le

/-- **Proposition 2.5 (Claim 5b, strict, via Claim 1)**:
For every balanced monotone Boolean `g : (Fin N → Bool) → ℝ` with `d(g) ≥ 1/32`
and every `ρ ∈ [99/100, 1)`, `E[F₉(T_ρ g)] < F₉(ρ)`. -/
theorem claim5b_high_rho_tail (hPSK : PeanoSteinKhintchine)
    {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    (hd : DistToDictatorsGe g (1 / 32))
    {ρ : ℝ} (hρ_lo : 99 / 100 ≤ ρ) (hρ_hi : ρ < 1) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ :=
  claim5b_high_rho_tail_of_W1_le hbal hB (claim1_structural_cap hPSK hB hmono hd).2 hρ_lo hρ_hi

/-- **Proposition 2.5 (Claim 5b, closed `[99/100, 1]`, via Claim 1)**. -/
theorem claim5b_high_rho_tail_Icc (hPSK : PeanoSteinKhintchine)
    {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    (hd : DistToDictatorsGe g (1 / 32))
    {ρ : ℝ} (hρ_lo : 99 / 100 ≤ ρ) (hρ_hi : ρ ≤ 1) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) ≤ YuQ9.Spec.F9 ρ :=
  claim5b_high_rho_tail_of_W1_le_Icc hbal hB (claim1_structural_cap hPSK hB hmono hd).2 hρ_lo hρ_hi

end YuQ9.Exterior


