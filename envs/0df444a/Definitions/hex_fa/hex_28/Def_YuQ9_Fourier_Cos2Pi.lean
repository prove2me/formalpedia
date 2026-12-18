-- Prove2me | Definitions.hex_fa.hex_28.Def_YuQ9_Fourier_Cos2Pi
-- name    : YuQ9_Fourier_Cos2Pi
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T06:19:54.156815+00:00
-- url     : https://prove2.me/theorems/fa28d48a-53be-57a7-afd8-08b4cc8d6389
-- title:
--   Upstream lift: YuQ9.Fourier.Cos2Pi
-- statement:
--   Verbatim lift of the upstream file YuQ9.Fourier.Cos2Pi from the symmetric-q-stability-lean Lean 4 release (arXiv:2612.11578). The file states: Exact integer-lattice cosine bound: for all `y : ℝ` and `m : ℤ`, `1 - cos(2π y) ≤ 2π² (y - m)²`. -/ The card preserves the upstream text exactly, with only the import lines rewritten to the platform's card module names.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Mathlib
import Definitions.hex_92.hex_57.Def_YuQ9_Fourier_BodyAux
import Definitions.hex_07.hex_86.Def_YuQ9_Fourier_GaussianAux
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Fourier.Cos2Pi`: Cosine-Lattice `2 S₄(c)` Bound (Proposition 4.2)

Formalizes Proposition 4.2 (`certify_cos2pi_d0_arb`) of `refs/yu_q9_end_to_end_proof.tex`:

1. Lattice cosine expectation lower bound (`cos2pi_prod_ge_Pmin`):
   `∏ cos(2π aⱼ) = E[cos(2π Y)] ≥ 1 - 2π²(1 - β - v) ≥ 1 - 2π²(1 - B_- - V_-) =: P_min`.
2. Sign & parity (`cos2pi_large_card_even`):
   When `B_+ < 3/4` and `P_min > 0`, `A = {j : |aⱼ| ∈ (1/4, B_+]}` has even cardinality `k = |A|`.
3. Strict convexity of `u ↦ -log(-cos(2π √u))` on `(1/16, 9/16)` (`convexOn_neg_log_neg_cos2pi_sqrt`),
   via `f''(u) = (π / (2 u^{3/2} cos² s)) (s - sin(2 s) / 2) > 0` (`s = 2π √u ∈ (π/2, 3π/2)`).
4. Jensen master bound (`prod_cos2pi_le_Gk`):
   - `k = 0`: `∏ cos(2π aⱼ) ≤ exp(-2π² V_-)`,
   - `k ≥ 2` even: `k/16 < U ≤ min(V_+, k B_+²)` and
     `∏ cos(2π aⱼ) ≤ G_k(U) := (-cos(2π √(U/k)))^k exp(-2π² max(0, V_- - U))`.
5. Monotonicity on all 3 regions:
   - Region 1 `(k/16, k/4]`: strictly increasing (`G_k_strictMonoOn_region1`),
   - Region 2 `(k/4, min(V_-, U_max)]`: monotone-separated panel upper bound (`G_k_panel_le_region2`),
   - Region 3 `[max(k/4, V_-), U_max]`: strictly decreasing (`G_k_strictAntiOn_region3`),
   and complete witness-driven Proposition 4.2 soundness (`cos2pi_certify_S4_or_exclude`).
-/

namespace YuQ9.Fourier

open Finset Set QStab QStab.HC

/-! ## 1. Lattice Cosine Lower Bound `∏ cos(2π aⱼ) ≥ P_min` -/

/-- Exact integer-lattice cosine bound: for all `y : ℝ` and `m : ℤ`,
`1 - cos(2π y) ≤ 2π² (y - m)²`. -/
theorem one_sub_cos_two_pi_le (y : ℝ) (m : ℤ) :
    1 - Real.cos (2 * Real.pi * y) ≤ 2 * Real.pi ^ 2 * (y - (m : ℝ)) ^ 2 := by
  have hper : Real.cos (2 * Real.pi * y) = Real.cos (2 * Real.pi * (y - (m : ℝ))) := by
    have heq : 2 * Real.pi * y = 2 * Real.pi * (y - (m : ℝ)) + (m : ℝ) * (2 * Real.pi) := by ring
    rw [heq, Real.cos_add_int_mul_two_pi]
  rw [hper]
  have htrig : 1 - Real.cos (2 * Real.pi * (y - (m : ℝ))) =
      2 * Real.sin (Real.pi * (y - (m : ℝ))) ^ 2 := by
    have hc := Real.cos_two_mul (Real.pi * (y - (m : ℝ)))
    rw [show 2 * (Real.pi * (y - (m : ℝ))) = 2 * Real.pi * (y - (m : ℝ)) by ring] at hc
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * (y - (m : ℝ)))
    linarith
  rw [htrig]
  have hsin : |Real.sin (Real.pi * (y - (m : ℝ)))| ≤ |Real.pi * (y - (m : ℝ))| :=
    Real.abs_sin_le_abs
  have hsq : Real.sin (Real.pi * (y - (m : ℝ))) ^ 2 ≤ (Real.pi * (y - (m : ℝ))) ^ 2 := by
    rw [← sq_abs (Real.sin _), ← sq_abs (Real.pi * (y - (m : ℝ)))]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  nlinarith

/-- Box lower bound `P_min = 1 - 2π² (1 - B_- - V_-)`. -/
noncomputable def cos2piPmin (B_lo V_lo : ℝ) : ℝ :=
  1 - 2 * Real.pi ^ 2 * (1 - B_lo - V_lo)

/-- **Proposition 4.2 Eq. (1845):** for a ternary section `c ∈ {-1, 0, +1}` with `E[c²] = 1 - β`
and linear part `Y = ∑ aⱼ zⱼ` (`E[Y²] = v`),
`∏ cos(2π aⱼ) = E[cos(2π Y)] ≥ 1 - 2π² (1 - β - v) ≥ cos2piPmin B_lo V_lo`. -/
theorem cos2pi_prod_ge_Pmin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_lo V_lo : ℝ} (hB : B_lo ≤ S.β) (hV : V_lo ≤ S.v) :
    cos2piPmin B_lo V_lo ≤ ∏ j : ι, Real.cos (2 * Real.pi * S.a j) := by
  have hprod : ∏ j : ι, Real.cos (2 * Real.pi * S.a j) =
      E (fun z => Real.cos (2 * Real.pi * S.Y z)) :=
    (E_cos_radSum S.a (2 * Real.pi)).symm
  rw [hprod]
  have hpt : ∀ z : ι → Bool,
      1 - 2 * Real.pi ^ 2 * (S.c z - S.Y z) ^ 2 ≤ Real.cos (2 * Real.pi * S.Y z) := by
    intro z
    have hsq_eq : (S.Y z - S.c z) ^ 2 = (S.c z - S.Y z) ^ 2 := by ring
    rcases S.hc_vals z with h | h | h
    · have := one_sub_cos_two_pi_le (S.Y z) (-1)
      push_cast at this; rw [h] at hsq_eq ⊢; linarith
    · have := one_sub_cos_two_pi_le (S.Y z) 0
      push_cast at this; rw [h] at hsq_eq ⊢; linarith
    · have := one_sub_cos_two_pi_le (S.Y z) 1
      push_cast at this; rw [h] at hsq_eq ⊢; linarith
  have hE_le : E (fun z => 1 - 2 * Real.pi ^ 2 * (S.c z - S.Y z) ^ 2) ≤
      E (fun z => Real.cos (2 * Real.pi * S.Y z)) := E_mono hpt
  have hE_val : E (fun z => 1 - 2 * Real.pi ^ 2 * (S.c z - S.Y z) ^ 2) =
      1 - 2 * Real.pi ^ 2 * (1 - S.β - S.v) := by
    have hrew : (fun z => 1 - 2 * Real.pi ^ 2 * (S.c z - S.Y z) ^ 2) =
        fun z => (1 : ℝ) + (-(2 * Real.pi ^ 2)) * (S.c z - S.Y z) ^ 2 := funext fun z => by ring
    rw [hrew, E_add, E_const, E_smul, S.E_c_sub_Y_sq]; ring
  rw [hE_val] at hE_le
  unfold cos2piPmin
  nlinarith [sq_nonneg Real.pi]

/-! ## 2. Sign Structure and Parity of `A = {j : |aⱼ| > 1/4}` -/

lemma cos2pi_small_bounds {a : ℝ} (ha : |a| ≤ 1 / 4) :
    0 ≤ Real.cos (2 * Real.pi * a) ∧
    Real.cos (2 * Real.pi * a) ≤ Real.exp (-(2 * Real.pi ^ 2 * a ^ 2)) := by
  have hx : |2 * Real.pi * a| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  have h := cos_le_exp_neg_sq_div_two hx
  refine ⟨h.1, h.2.trans_eq ?_⟩
  congr 1; ring

lemma cos2pi_large_neg {a : ℝ} (ha1 : 1 / 4 < |a|) (ha2 : |a| < 3 / 4) :
    Real.cos (2 * Real.pi * a) < 0 := by
  have hev : Real.cos (2 * Real.pi * a) = Real.cos (2 * Real.pi * |a|) := by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
  rw [hev]
  have hshift : Real.cos (2 * Real.pi * |a|) = -Real.cos (2 * Real.pi * |a| - Real.pi) := by
    rw [Real.cos_sub_pi]; ring
  rw [hshift]
  have hpos : 0 < Real.cos (2 * Real.pi * |a| - Real.pi) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  linarith

/-- Parity theorem: if `∀ j, |a j| < 3/4` and `0 < ∏ cos(2π aⱼ)`, then
`A = {j : 1/4 < |a j|}` has even cardinality `k = |A|`. -/
theorem cos2pi_large_card_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (hcap : ∀ j, |a j| < 3 / 4)
    (hpos : 0 < ∏ j : ι, Real.cos (2 * Real.pi * a j)) :
    Even (Finset.univ.filter (fun j : ι => 1 / 4 < |a j|)).card := by
  set A : Finset ι := Finset.univ.filter (fun j : ι => 1 / 4 < |a j|)
  have hsplit : ∏ j : ι, Real.cos (2 * Real.pi * a j) =
      (∏ j ∈ A, Real.cos (2 * Real.pi * a j)) * (∏ j ∈ Finset.univ \ A, Real.cos (2 * Real.pi * a j)) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ A)]
  have hA_eq : ∏ j ∈ A, Real.cos (2 * Real.pi * a j) =
      (-1 : ℝ) ^ A.card * ∏ j ∈ A, (-Real.cos (2 * Real.pi * a j)) := by
    calc ∏ j ∈ A, Real.cos (2 * Real.pi * a j)
        = ∏ j ∈ A, ((-1 : ℝ) * (-Real.cos (2 * Real.pi * a j))) :=
          Finset.prod_congr rfl fun j _ => by ring
      _ = (∏ _j ∈ A, (-1 : ℝ)) * ∏ j ∈ A, (-Real.cos (2 * Real.pi * a j)) := Finset.prod_mul_distrib
      _ = (-1 : ℝ) ^ A.card * ∏ j ∈ A, (-Real.cos (2 * Real.pi * a j)) := by rw [Finset.prod_const]
  have hprodA_nn : 0 ≤ ∏ j ∈ A, (-Real.cos (2 * Real.pi * a j)) :=
    Finset.prod_nonneg fun j hj => by
      have hj1 : 1 / 4 < |a j| := (Finset.mem_filter.mp hj).2
      linarith [cos2pi_large_neg hj1 (hcap j)]
  have hprodB_nn : 0 ≤ ∏ j ∈ Finset.univ \ A, Real.cos (2 * Real.pi * a j) :=
    Finset.prod_nonneg fun j hj => by
      have hj1 : |a j| ≤ 1 / 4 := by
        have hnot : j ∉ A := (Finset.mem_sdiff.mp hj).2
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact hnot
      exact (cos2pi_small_bounds hj1).1
  by_contra hnot_even
  have hodd : Odd A.card := Nat.not_even_iff_odd.mp hnot_even
  have hneg1 : (-1 : ℝ) ^ A.card = -1 := Odd.neg_one_pow hodd
  rw [hsplit, hA_eq, hneg1] at hpos
  nlinarith [mul_nonneg hprodA_nn hprodB_nn]

/-! ## 3. Convexity of `f(u) = -log(-cos(2π √u))` on `(1/16, 9/16)` -/

/-- Auxiliary convex potential `f(u) = -log(-cos(2π √u))` on `(1/16, 9/16)`. -/
noncomputable def negLogNegCos2PiSqrt (u : ℝ) : ℝ :=
  -Real.log (-Real.cos (2 * Real.pi * Real.sqrt u))

private lemma neg_cos_two_pi_sqrt_pos {u : ℝ} (hu : u ∈ Ioo (1 / 16 : ℝ) (9 / 16)) :
    0 < -Real.cos (2 * Real.pi * Real.sqrt u) := by
  have hsq1 : 1 / 4 < Real.sqrt u := by
    rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) hu.1
  have hsq2 : Real.sqrt u < 3 / 4 := by
    rw [show (3 / 4 : ℝ) = Real.sqrt (9 / 16) by norm_num]
    exact Real.sqrt_lt_sqrt (by linarith [hu.1]) hu.2
  have hneg := cos2pi_large_neg (a := Real.sqrt u)
    (by rwa [abs_of_nonneg (Real.sqrt_nonneg u)])
    (by rwa [abs_of_nonneg (Real.sqrt_nonneg u)])
  linarith

private lemma hasDerivAt_negLogNegCos2PiSqrt {u : ℝ} (hu : u ∈ Ioo (1 / 16 : ℝ) (9 / 16)) :
    HasDerivAt negLogNegCos2PiSqrt
      ((Real.pi / Real.sqrt u) * Real.tan (2 * Real.pi * Real.sqrt u)) u := by
  have hu0 : 0 < u := by linarith [hu.1]
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  have hnc : 0 < -Real.cos (2 * Real.pi * Real.sqrt u) := neg_cos_two_pi_sqrt_pos hu
  have hc_ne : Real.cos (2 * Real.pi * Real.sqrt u) ≠ 0 := by linarith
  have hs : HasDerivAt (fun x => 2 * Real.pi * Real.sqrt x) (Real.pi / Real.sqrt u) u := by
    have h1 := ((hasDerivAt_id u).sqrt hu0.ne').const_mul (2 * Real.pi)
    refine h1.congr_deriv ?_
    simp only [id_eq]
    field_simp [hsu.ne']
  have hcos : HasDerivAt (fun x => -Real.cos (2 * Real.pi * Real.sqrt x))
      (Real.sin (2 * Real.pi * Real.sqrt u) * (Real.pi / Real.sqrt u)) u := by
    have h1 := ((Real.hasDerivAt_cos (2 * Real.pi * Real.sqrt u)).comp u hs).neg
    exact h1.congr_deriv (by ring)
  have hlog := (hcos.log hnc.ne').neg
  refine hlog.congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hc_ne]

private lemma hasDerivAt_negLogNegCos2PiSqrt_deriv {u : ℝ} (hu : u ∈ Ioo (1 / 16 : ℝ) (9 / 16)) :
    HasDerivAt (fun x => (Real.pi / Real.sqrt x) * Real.tan (2 * Real.pi * Real.sqrt x))
      ((Real.pi / (2 * u * Real.sqrt u * Real.cos (2 * Real.pi * Real.sqrt u) ^ 2)) *
        (2 * Real.pi * Real.sqrt u - (1 / 2 : ℝ) * Real.sin (2 * (2 * Real.pi * Real.sqrt u)))) u := by
  have hu0 : 0 < u := by linarith [hu.1]
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  have hsu2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0.le
  have hnc : 0 < -Real.cos (2 * Real.pi * Real.sqrt u) := neg_cos_two_pi_sqrt_pos hu
  have hc_ne : Real.cos (2 * Real.pi * Real.sqrt u) ≠ 0 := by linarith
  have hsq_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u :=
    (hasDerivAt_id u).sqrt hu0.ne'
  have h1 : HasDerivAt (fun x => Real.pi / Real.sqrt x) (-(Real.pi / (2 * u * Real.sqrt u))) u := by
    have h := (hasDerivAt_const u Real.pi).div hsq_d hsu.ne'
    refine h.congr_deriv ?_
    simp only [zero_mul, zero_sub]
    field_simp [hsu.ne', hu0.ne']
    nlinarith [hsu2]
  have hs : HasDerivAt (fun x => 2 * Real.pi * Real.sqrt x) (Real.pi / Real.sqrt u) u := by
    have h := hsq_d.const_mul (2 * Real.pi)
    refine h.congr_deriv ?_; field_simp [hsu.ne']
  have h2 : HasDerivAt (fun x => Real.tan (2 * Real.pi * Real.sqrt x))
      ((1 / Real.cos (2 * Real.pi * Real.sqrt u) ^ 2) * (Real.pi / Real.sqrt u)) u := by
    change HasDerivAt (Real.tan ∘ fun x => 2 * Real.pi * Real.sqrt x) _ u
    exact (Real.hasDerivAt_tan hc_ne).comp u hs
  refine (h1.mul h2).congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul]
  field_simp [hsu.ne', hu0.ne', hc_ne]
  have hsq' : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0.le
  rw [← hsq', Real.sqrt_mul_self hsu.le]; ring

/-- **Convexity of `u ↦ -log(-cos(2π √u))` on `(1/16, 9/16)`** (Proposition 4.2, eq. (1879)). -/
theorem convexOn_negLogNegCos2PiSqrt :
    ConvexOn ℝ (Ioo (1 / 16 : ℝ) (9 / 16)) negLogNegCos2PiSqrt := by
  have hmono_deriv : MonotoneOn
      (fun x => (Real.pi / Real.sqrt x) * Real.tan (2 * Real.pi * Real.sqrt x))
      (Ioo (1 / 16 : ℝ) (9 / 16)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun u hu => (hasDerivAt_negLogNegCos2PiSqrt_deriv hu).continuousAt.continuousWithinAt)
      (fun u hu => by
        rw [interior_Ioo] at hu
        exact (hasDerivAt_negLogNegCos2PiSqrt_deriv hu).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [interior_Ioo] at hu
        rw [(hasDerivAt_negLogNegCos2PiSqrt_deriv hu).deriv]
        have hu0 : 0 < u := by linarith [hu.1]
        have hsu : 1 / 4 < Real.sqrt u := by
          rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by norm_num]
          exact Real.sqrt_lt_sqrt (by norm_num) hu.1
        have hnc : 0 < -Real.cos (2 * Real.pi * Real.sqrt u) := neg_cos_two_pi_sqrt_pos hu
        have hc2 : 0 < Real.cos (2 * Real.pi * Real.sqrt u) ^ 2 := sq_pos_of_ne_zero (by linarith)
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hs_gt : 1 / 2 < 2 * Real.pi * Real.sqrt u := by nlinarith
        have hsin_le : Real.sin (2 * (2 * Real.pi * Real.sqrt u)) ≤ 1 := Real.sin_le_one _
        refine mul_nonneg (by positivity) (by linarith))
  have hderiv_mono : MonotoneOn (deriv negLogNegCos2PiSqrt) (interior (Ioo (1 / 16 : ℝ) (9 / 16))) := by
    intro x hx y hy hxy
    rw [interior_Ioo] at hx hy
    rw [(hasDerivAt_negLogNegCos2PiSqrt hx).deriv, (hasDerivAt_negLogNegCos2PiSqrt hy).deriv]
    exact hmono_deriv hx hy hxy
  exact hderiv_mono.convexOn_of_deriv (convex_Ioo _ _)
    (fun u hu => (hasDerivAt_negLogNegCos2PiSqrt hu).continuousAt.continuousWithinAt)
    (fun u hu => by
      rw [interior_Ioo] at hu
      exact (hasDerivAt_negLogNegCos2PiSqrt hu).differentiableAt.differentiableWithinAt)

/-! ## 4. Master `G_k(U)` Bound and Monotonicity on All Three Regions -/

/-- Upper envelope `G_k(U) = (-cos(2π √(U/k)))^k exp(-2π² max(0, V_- - U))` (eq. (1857)). -/
noncomputable def G_k (V_lo : ℝ) (k : ℕ) (U : ℝ) : ℝ :=
  (-Real.cos (2 * Real.pi * Real.sqrt (U / k))) ^ k *
    Real.exp (-(2 * Real.pi ^ 2 * max 0 (V_lo - U)))

/-- Case `k = 0`: if all `|a j| ≤ 1/4`, then `∏ cos(2π aⱼ) ≤ exp(-2π² V_-)`. -/
theorem prod_cos2pi_le_exp_of_k_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {V_lo : ℝ} (hv : V_lo ≤ ∑ j : ι, a j ^ 2)
    (hsmall : ∀ j, |a j| ≤ 1 / 4) :
    ∏ j : ι, Real.cos (2 * Real.pi * a j) ≤ Real.exp (-(2 * Real.pi ^ 2 * V_lo)) := by
  calc ∏ j : ι, Real.cos (2 * Real.pi * a j)
      ≤ ∏ j : ι, Real.exp (-(2 * Real.pi ^ 2 * a j ^ 2)) :=
        Finset.prod_le_prod (fun j _ => (cos2pi_small_bounds (hsmall j)).1)
          (fun j _ => (cos2pi_small_bounds (hsmall j)).2)
    _ = Real.exp (∑ j : ι, -(2 * Real.pi ^ 2 * a j ^ 2)) := (Real.exp_sum _ _).symm
    _ = Real.exp (-(2 * Real.pi ^ 2 * ∑ j : ι, a j ^ 2)) := by
        congr 1; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    _ ≤ Real.exp (-(2 * Real.pi ^ 2 * V_lo)) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg Real.pi])

/-- **Master `G_k(U)` Upper Bound (Proposition 4.2, eq. (1856)):**
for even `k = |A| ≥ 2`, letting `U = ∑_{j ∈ A} aⱼ²`, we have
`k/16 < U ≤ min(V_+, k B_+²)` and `∏ cos(2π aⱼ) ≤ G_k V_- k U`. -/
theorem prod_cos2pi_le_Gk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {B_hi V_lo V_hi : ℝ}
    (hB34 : B_hi < 3 / 4) (hcap : ∀ j, |a j| ≤ B_hi)
    (hVlo : V_lo ≤ ∑ j : ι, a j ^ 2) (hVhi : ∑ j : ι, a j ^ 2 ≤ V_hi)
    (hA_even : Even (Finset.univ.filter (fun j : ι => 1 / 4 < |a j|)).card)
    (hA_pos : 0 < (Finset.univ.filter (fun j : ι => 1 / 4 < |a j|)).card) :
    let A := Finset.univ.filter (fun j : ι => 1 / 4 < |a j|)
    let k := A.card
    let U := ∑ j ∈ A, a j ^ 2
    (k : ℝ) / 16 < U ∧ U ≤ min V_hi ((k : ℝ) * B_hi ^ 2) ∧
      ∏ j : ι, Real.cos (2 * Real.pi * a j) ≤ G_k V_lo k U := by
  intro A k U
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hA_pos
  have hU_lo : (k : ℝ) / 16 < U := by
    have hlt : ∑ _j ∈ A, (1 / 16 : ℝ) < ∑ j ∈ A, a j ^ 2 := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hA_pos) fun j hj => ?_
      have hj1 : 1 / 4 < |a j| := (Finset.mem_filter.mp hj).2
      rw [← sq_abs (a j)]; nlinarith
    simp only [Finset.sum_const, nsmul_eq_mul] at hlt
    dsimp [U, k]; linarith
  have hU_hi1 : U ≤ V_hi := by
    calc U = ∑ j ∈ A, a j ^ 2 := rfl
      _ ≤ ∑ j : ι, a j ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ ≤ V_hi := hVhi
  have hU_hi2 : U ≤ (k : ℝ) * B_hi ^ 2 := by
    calc U = ∑ j ∈ A, a j ^ 2 := rfl
      _ ≤ ∑ _j ∈ A, B_hi ^ 2 := Finset.sum_le_sum fun j _ => by
          rw [← sq_abs (a j)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcap j) 2
      _ = (k : ℝ) * B_hi ^ 2 := by simp [k]
  refine ⟨hU_lo, le_min hU_hi1 hU_hi2, ?_⟩
  -- Split product into `A` and `univ \ A`:
  have hsplit : ∏ j : ι, Real.cos (2 * Real.pi * a j) =
      (∏ j ∈ A, (-Real.cos (2 * Real.pi * a j))) *
        (∏ j ∈ Finset.univ \ A, Real.cos (2 * Real.pi * a j)) := by
    have h1 : ∏ j : ι, Real.cos (2 * Real.pi * a j) =
        (∏ j ∈ A, Real.cos (2 * Real.pi * a j)) *
          (∏ j ∈ Finset.univ \ A, Real.cos (2 * Real.pi * a j)) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ A)]
    have h2 : ∏ j ∈ A, Real.cos (2 * Real.pi * a j) =
        (-1 : ℝ) ^ k * ∏ j ∈ A, (-Real.cos (2 * Real.pi * a j)) := by
      calc ∏ j ∈ A, Real.cos (2 * Real.pi * a j)
          = ∏ j ∈ A, ((-1 : ℝ) * (-Real.cos (2 * Real.pi * a j))) :=
            Finset.prod_congr rfl fun _ _ => by ring
        _ = (∏ _j ∈ A, (-1 : ℝ)) * ∏ j ∈ A, (-Real.cos (2 * Real.pi * a j)) := Finset.prod_mul_distrib
        _ = (-1 : ℝ) ^ k * ∏ j ∈ A, (-Real.cos (2 * Real.pi * a j)) := by rw [Finset.prod_const]
    rw [h1, h2, Even.neg_one_pow hA_even, one_mul]
  -- Bound the `A`-part via Jensen on `negLogNegCos2PiSqrt`:
  have hA_bound : ∏ j ∈ A, (-Real.cos (2 * Real.pi * a j)) ≤
      (-Real.cos (2 * Real.pi * Real.sqrt (U / k))) ^ k := by
    have hw_nn : ∀ j ∈ A, (0 : ℝ) ≤ 1 / (k : ℝ) := fun _ _ => by positivity
    have hw_sum : ∑ _j ∈ A, (1 / (k : ℝ)) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      exact div_self hk_pos.ne'
    have hmem : ∀ j ∈ A, a j ^ 2 ∈ Ioo (1 / 16 : ℝ) (9 / 16) := fun j hj => by
      have hj1 : 1 / 4 < |a j| := (Finset.mem_filter.mp hj).2
      have hj2 : |a j| < 3 / 4 := (hcap j).trans_lt hB34
      rw [← sq_abs (a j)]
      exact ⟨by nlinarith, by nlinarith [abs_nonneg (a j)]⟩
    have hjensen := convexOn_negLogNegCos2PiSqrt.map_sum_le hw_nn hw_sum hmem
    have hcenter : ∑ j ∈ A, (1 / (k : ℝ)) • a j ^ 2 = U / (k : ℝ) := by
      simp only [smul_eq_mul]
      rw [← Finset.mul_sum]; dsimp [U]; ring
    rw [hcenter] at hjensen
    have hU_mem : U / (k : ℝ) ∈ Ioo (1 / 16 : ℝ) (9 / 16) := by
      constructor
      · rw [lt_div_iff₀ hk_pos]; linarith
      · rw [div_lt_iff₀ hk_pos]
        have hB2 : B_hi ^ 2 < 9 / 16 := by
          have hB0 : 0 ≤ B_hi := (abs_nonneg _).trans (hcap (Finset.card_pos.mp hA_pos).choose)
          nlinarith
        nlinarith
    have hlog_sum : ∑ j ∈ A, Real.log (-Real.cos (2 * Real.pi * a j)) ≤
        (k : ℝ) * Real.log (-Real.cos (2 * Real.pi * Real.sqrt (U / k))) := by
      simp only [smul_eq_mul, negLogNegCos2PiSqrt] at hjensen
      have hsq_a : ∀ j ∈ A, Real.cos (2 * Real.pi * Real.sqrt (a j ^ 2)) = Real.cos (2 * Real.pi * a j) := by
        intro j _
        rw [Real.sqrt_sq_eq_abs]
        rcases le_total 0 (a j) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
      have hrew : ∑ j ∈ A, (1 / (k : ℝ)) * (-Real.log (-Real.cos (2 * Real.pi * Real.sqrt (a j ^ 2)))) =
          -(1 / (k : ℝ)) * ∑ j ∈ A, Real.log (-Real.cos (2 * Real.pi * a j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => by rw [hsq_a j hj]; ring
      rw [hrew] at hjensen
      have hmul := mul_le_mul_of_nonneg_left hjensen hk_pos.le
      have hcancel : (k : ℝ) * (-(1 / (k : ℝ)) * ∑ j ∈ A, Real.log (-Real.cos (2 * Real.pi * a j))) =
          -∑ j ∈ A, Real.log (-Real.cos (2 * Real.pi * a j)) := by
        field_simp [hk_pos.ne']
      linarith
    have hposA : ∀ j ∈ A, 0 < -Real.cos (2 * Real.pi * a j) := fun j hj => by
      have hj1 : 1 / 4 < |a j| := (Finset.mem_filter.mp hj).2
      linarith [cos2pi_large_neg hj1 ((hcap j).trans_lt hB34)]
    have hpos_avg : 0 < -Real.cos (2 * Real.pi * Real.sqrt (U / k)) := neg_cos_two_pi_sqrt_pos hU_mem
    have hexp := Real.exp_le_exp.mpr hlog_sum
    rw [Real.exp_sum] at hexp
    have hL : ∏ j ∈ A, Real.exp (Real.log (-Real.cos (2 * Real.pi * a j))) =
        ∏ j ∈ A, (-Real.cos (2 * Real.pi * a j)) :=
      Finset.prod_congr rfl fun j hj => Real.exp_log (hposA j hj)
    have hR : Real.exp ((k : ℝ) * Real.log (-Real.cos (2 * Real.pi * Real.sqrt (U / k)))) =
        (-Real.cos (2 * Real.pi * Real.sqrt (U / k))) ^ k := by
      rw [mul_comm, ← Real.rpow_def_of_pos hpos_avg, Real.rpow_natCast]
    rwa [hL, hR] at hexp
  -- Bound the `univ \ A`-part by `exp(-2π² max(0, V_- - U))`:
  have hB_bound : ∏ j ∈ Finset.univ \ A, Real.cos (2 * Real.pi * a j) ≤
      Real.exp (-(2 * Real.pi ^ 2 * max 0 (V_lo - U))) := by
    have hsmall : ∀ j ∈ Finset.univ \ A, |a j| ≤ 1 / 4 := fun j hj => by
      have hnot : j ∉ A := (Finset.mem_sdiff.mp hj).2
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact hnot
    have hsum_rem : max 0 (V_lo - U) ≤ ∑ j ∈ Finset.univ \ A, a j ^ 2 := by
      have hsum_split : U + ∑ j ∈ Finset.univ \ A, a j ^ 2 = ∑ j : ι, a j ^ 2 := by
        dsimp [U]; exact Finset.sum_add_sum_compl A (fun j => a j ^ 2)
      exact max_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith)
    calc ∏ j ∈ Finset.univ \ A, Real.cos (2 * Real.pi * a j)
        ≤ ∏ j ∈ Finset.univ \ A, Real.exp (-(2 * Real.pi ^ 2 * a j ^ 2)) :=
          Finset.prod_le_prod (fun j hj => (cos2pi_small_bounds (hsmall j hj)).1)
            (fun j hj => (cos2pi_small_bounds (hsmall j hj)).2)
      _ = Real.exp (∑ j ∈ Finset.univ \ A, -(2 * Real.pi ^ 2 * a j ^ 2)) := (Real.exp_sum _ _).symm
      _ = Real.exp (-(2 * Real.pi ^ 2 * ∑ j ∈ Finset.univ \ A, a j ^ 2)) := by
          congr 1; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      _ ≤ Real.exp (-(2 * Real.pi ^ 2 * max 0 (V_lo - U))) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg Real.pi])
  have hprodA_nn : 0 ≤ ∏ j ∈ A, (-Real.cos (2 * Real.pi * a j)) :=
    Finset.prod_nonneg fun j hj => by
      have hj1 : 1 / 4 < |a j| := (Finset.mem_filter.mp hj).2
      linarith [cos2pi_large_neg hj1 ((hcap j).trans_lt hB34)]
  have hprodB_nn : 0 ≤ ∏ j ∈ Finset.univ \ A, Real.cos (2 * Real.pi * a j) :=
    Finset.prod_nonneg fun j hj => by
      have hnot : j ∉ A := (Finset.mem_sdiff.mp hj).2
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact (cos2pi_small_bounds hnot).1
  rw [hsplit]
  unfold G_k
  exact mul_le_mul hA_bound hB_bound hprodB_nn (by
    have hU_mem : U / (k : ℝ) ∈ Ioo (1 / 16 : ℝ) (9 / 16) := by
      constructor
      · rw [lt_div_iff₀ hk_pos]; linarith
      · rw [div_lt_iff₀ hk_pos]
        have hB0 : 0 ≤ B_hi := (abs_nonneg _).trans (hcap (Finset.card_pos.mp hA_pos).choose)
        have hB2 : B_hi ^ 2 < 9 / 16 := by nlinarith
        nlinarith
    exact pow_nonneg (neg_cos_two_pi_sqrt_pos hU_mem).le k)

/-! ## 5. Monotonicity on All Three Regions and Witness-Driven Proposition 4.2 Soundness -/

/-- **Region 1:** `U ↦ G_k V_lo k U` is strictly increasing on `(k/16, k/4]` (`k ≥ 1`). -/
theorem G_k_strictMonoOn_region1 (V_lo : ℝ) {k : ℕ} (hk : 0 < k) :
    StrictMonoOn (G_k V_lo k) (Ioc ((k : ℝ) / 16) ((k : ℝ) / 4)) := by
  intro U₁ hU₁ U₂ hU₂ hlt
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hs1_lo : Real.pi / 2 < 2 * Real.pi * Real.sqrt (U₁ / k) := by
    have h1 : 1 / 4 < Real.sqrt (U₁ / k) := by
      rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by rw [lt_div_iff₀ hkpos]; linarith [hU₁.1])
    nlinarith [Real.pi_pos]
  have hs2_hi : 2 * Real.pi * Real.sqrt (U₂ / k) ≤ Real.pi := by
    have h2 : Real.sqrt (U₂ / k) ≤ 1 / 2 := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
      exact Real.sqrt_le_sqrt (by rw [div_le_iff₀ hkpos]; linarith [hU₂.2])
    nlinarith [Real.pi_pos]
  have hs_lt : 2 * Real.pi * Real.sqrt (U₁ / k) < 2 * Real.pi * Real.sqrt (U₂ / k) := by
    have hU1_nn : 0 ≤ U₁ := by linarith [hU₁.1, hkpos]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    exact Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right hlt hkpos)
  have hcos_lt : Real.cos (2 * Real.pi * Real.sqrt (U₂ / k)) < Real.cos (2 * Real.pi * Real.sqrt (U₁ / k)) :=
    Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], hs_lt.le.trans hs2_hi⟩
      ⟨by linarith [Real.pi_pos], hs2_hi⟩ hs_lt
  have hnc1_pos : 0 < -Real.cos (2 * Real.pi * Real.sqrt (U₁ / k)) := by
    have hneg : Real.cos (2 * Real.pi * Real.sqrt (U₁ / k)) < 0 := by
      have hshift : Real.cos (2 * Real.pi * Real.sqrt (U₁ / k)) =
          -Real.cos (2 * Real.pi * Real.sqrt (U₁ / k) - Real.pi) := by rw [Real.cos_sub_pi]; ring
      rw [hshift]
      have hpos : 0 < Real.cos (2 * Real.pi * Real.sqrt (U₁ / k) - Real.pi) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
      linarith
    linarith
  have hpow_lt : (-Real.cos (2 * Real.pi * Real.sqrt (U₁ / k))) ^ k <
      (-Real.cos (2 * Real.pi * Real.sqrt (U₂ / k))) ^ k :=
    pow_lt_pow_left₀ (by linarith) hnc1_pos.le hk.ne'
  have hexp_le : Real.exp (-(2 * Real.pi ^ 2 * max 0 (V_lo - U₁))) ≤
      Real.exp (-(2 * Real.pi ^ 2 * max 0 (V_lo - U₂))) := by
    refine Real.exp_le_exp.mpr ?_
    have hmax : max 0 (V_lo - U₂) ≤ max 0 (V_lo - U₁) := max_le_max_left 0 (by linarith)
    nlinarith [sq_nonneg Real.pi]
  unfold G_k
  calc (-Real.cos (2 * Real.pi * Real.sqrt (U₁ / k))) ^ k *
        Real.exp (-(2 * Real.pi ^ 2 * max 0 (V_lo - U₁)))
      < (-Real.cos (2 * Real.pi * Real.sqrt (U₂ / k))) ^ k *
        Real.exp (-(2 * Real.pi ^ 2 * max 0 (V_lo - U₁))) :=
        mul_lt_mul_of_pos_right hpow_lt (Real.exp_pos _)
    _ ≤ (-Real.cos (2 * Real.pi * Real.sqrt (U₂ / k))) ^ k *
        Real.exp (-(2 * Real.pi ^ 2 * max 0 (V_lo - U₂))) :=
        mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (by linarith) k)

/-- **Region 2:** monotone-separated panel upper bound on `[t_a, t_b] ⊆ [k/4, 9k/16)` with `t_b ≤ V_-`:
`G_k V_- k U ≤ (-cos(2π √(t_a / k)))^k exp(-2π² (V_- - t_b))`. -/
theorem G_k_panel_le_region2 {V_lo t_a t_b U : ℝ} {k : ℕ} (hk : 0 < k)
    (hta_ge : (k : ℝ) / 4 ≤ t_a) (hU_lo : t_a ≤ U) (hU_hi : U ≤ t_b)
    (htb_lt : t_b < 9 * (k : ℝ) / 16) (_htb_V : t_b ≤ V_lo) :
    G_k V_lo k U ≤ (-Real.cos (2 * Real.pi * Real.sqrt (t_a / k))) ^ k *
      Real.exp (-(2 * Real.pi ^ 2 * (V_lo - t_b))) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsa_ge : Real.pi ≤ 2 * Real.pi * Real.sqrt (t_a / k) := by
    have h1 : 1 / 2 ≤ Real.sqrt (t_a / k) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
      exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ hkpos]; linarith)
    nlinarith [Real.pi_pos]
  have hsU_le : 2 * Real.pi * Real.sqrt (U / k) < 3 * Real.pi / 2 := by
    have hU_nn : 0 ≤ U := by linarith [hta_ge, hU_lo, hkpos]
    have h2 : Real.sqrt (U / k) < 3 / 4 := by
      rw [show (3 / 4 : ℝ) = Real.sqrt (9 / 16) by norm_num]
      exact Real.sqrt_lt_sqrt (by positivity) (by rw [div_lt_iff₀ hkpos]; linarith)
    nlinarith [Real.pi_pos]
  have hs_le : 2 * Real.pi * Real.sqrt (t_a / k) ≤ 2 * Real.pi * Real.sqrt (U / k) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hU_lo hkpos.le)) (by positivity)
  have hcos_le : Real.cos (2 * Real.pi * Real.sqrt (t_a / k)) ≤ Real.cos (2 * Real.pi * Real.sqrt (U / k)) := by
    have h1 : Real.cos (2 * Real.pi * Real.sqrt (t_a / k)) =
        -Real.cos (2 * Real.pi * Real.sqrt (t_a / k) - Real.pi) := by rw [Real.cos_sub_pi]; ring
    have h2 : Real.cos (2 * Real.pi * Real.sqrt (U / k)) =
        -Real.cos (2 * Real.pi * Real.sqrt (U / k) - Real.pi) := by rw [Real.cos_sub_pi]; ring
    rw [h1, h2]
    have hmono := Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith :
        2 * Real.pi * Real.sqrt (t_a / k) - Real.pi ≤ 2 * Real.pi * Real.sqrt (U / k) - Real.pi)
    linarith
  have hncU_nn : 0 ≤ -Real.cos (2 * Real.pi * Real.sqrt (U / k)) := by
    have h2 : Real.cos (2 * Real.pi * Real.sqrt (U / k)) =
        -Real.cos (2 * Real.pi * Real.sqrt (U / k) - Real.pi) := by rw [Real.cos_sub_pi]; ring
    rw [h2, neg_neg]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hpow_le : (-Real.cos (2 * Real.pi * Real.sqrt (U / k))) ^ k ≤
      (-Real.cos (2 * Real.pi * Real.sqrt (t_a / k))) ^ k :=
    pow_le_pow_left₀ hncU_nn (by linarith) k
  have hexp_le : Real.exp (-(2 * Real.pi ^ 2 * max 0 (V_lo - U))) ≤
      Real.exp (-(2 * Real.pi ^ 2 * (V_lo - t_b))) := by
    refine Real.exp_le_exp.mpr ?_
    have hmax : V_lo - t_b ≤ max 0 (V_lo - U) := le_max_of_le_right (by linarith)
    nlinarith [sq_nonneg Real.pi]
  unfold G_k
  exact mul_le_mul hpow_le hexp_le (Real.exp_pos _).le (pow_nonneg (by linarith) k)

/-- **Region 3:** `U ↦ G_k V_lo k U` is strictly decreasing on `[max(k/4, V_-), 9k/16)` (`k ≥ 1`). -/
theorem G_k_strictAntiOn_region3 (V_lo : ℝ) {k : ℕ} (hk : 0 < k) :
    StrictAntiOn (G_k V_lo k) (Ico (max ((k : ℝ) / 4) V_lo) (9 * (k : ℝ) / 16)) := by
  intro U₁ hU₁ U₂ hU₂ hlt
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hU₁_V : V_lo ≤ U₁ := (le_max_right _ _).trans hU₁.1
  have hU₂_V : V_lo ≤ U₂ := hU₁_V.trans hlt.le
  have hmax1 : max 0 (V_lo - U₁) = 0 := max_eq_left (by linarith)
  have hmax2 : max 0 (V_lo - U₂) = 0 := max_eq_left (by linarith)
  unfold G_k
  rw [hmax1, hmax2, mul_zero, neg_zero, Real.exp_zero, mul_one, mul_one]
  have hs1_ge : Real.pi ≤ 2 * Real.pi * Real.sqrt (U₁ / k) := by
    have h1 : 1 / 2 ≤ Real.sqrt (U₁ / k) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
      exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ hkpos]; linarith [(le_max_left _ _).trans hU₁.1])
    nlinarith [Real.pi_pos]
  have hU1_nn : 0 ≤ U₁ := by linarith [(le_max_left _ _).trans hU₁.1, hkpos]
  have hU2_nn : 0 ≤ U₂ := hU1_nn.trans hlt.le
  have hs2_lt : 2 * Real.pi * Real.sqrt (U₂ / k) < 3 * Real.pi / 2 := by
    have h2 : Real.sqrt (U₂ / k) < 3 / 4 := by
      rw [show (3 / 4 : ℝ) = Real.sqrt (9 / 16) by norm_num]
      exact Real.sqrt_lt_sqrt (by positivity) (by rw [div_lt_iff₀ hkpos]; linarith [hU₂.2])
    nlinarith [Real.pi_pos]
  have hs_lt : 2 * Real.pi * Real.sqrt (U₁ / k) < 2 * Real.pi * Real.sqrt (U₂ / k) :=
    mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right hlt hkpos))
      (by positivity)
  have hcos_lt : Real.cos (2 * Real.pi * Real.sqrt (U₁ / k)) < Real.cos (2 * Real.pi * Real.sqrt (U₂ / k)) := by
    have h1 : Real.cos (2 * Real.pi * Real.sqrt (U₁ / k)) =
        -Real.cos (2 * Real.pi * Real.sqrt (U₁ / k) - Real.pi) := by rw [Real.cos_sub_pi]; ring
    have h2 : Real.cos (2 * Real.pi * Real.sqrt (U₂ / k)) =
        -Real.cos (2 * Real.pi * Real.sqrt (U₂ / k) - Real.pi) := by rw [Real.cos_sub_pi]; ring
    rw [h1, h2]
    have hanti := Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith : 2 * Real.pi * Real.sqrt (U₁ / k) - Real.pi < 2 * Real.pi * Real.sqrt (U₂ / k) - Real.pi)
    linarith
  have hnc2_pos : 0 < -Real.cos (2 * Real.pi * Real.sqrt (U₂ / k)) := by
    have h2 : Real.cos (2 * Real.pi * Real.sqrt (U₂ / k)) =
        -Real.cos (2 * Real.pi * Real.sqrt (U₂ / k) - Real.pi) := by rw [Real.cos_sub_pi]; ring
    rw [h2, neg_neg]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  exact pow_lt_pow_left₀ (by linarith) hnc2_pos.le hk.ne'

/-- Cauchy–Schwarz on `A`: if `U_lb ≤ ∑_{j ∈ A} aⱼ²` and `U_lb ≥ 0`, then `U_lb² / |A| ≤ S₄(c)`. -/
theorem S4c_ge_U_lb_sq_div_k {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (A : Finset ι) {U_lb : ℝ} (hA : 0 < A.card) (hU0 : 0 ≤ U_lb)
    (hU : U_lb ≤ ∑ j ∈ A, a j ^ 2) :
    U_lb ^ 2 / (A.card : ℝ) ≤ pow_sum a 4 := by
  have hkpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA
  rw [div_le_iff₀ hkpos]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) (fun j => a j ^ 2)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have h4 : ∑ j ∈ A, (a j ^ 2) ^ 2 ≤ pow_sum a 4 := by
    unfold pow_sum
    calc ∑ j ∈ A, (a j ^ 2) ^ 2
        = ∑ j ∈ A, a j ^ 4 := Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j : ι, a j ^ 4 := Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
  have hsq : U_lb ^ 2 ≤ (∑ j ∈ A, a j ^ 2) ^ 2 := pow_le_pow_left₀ hU0 hU 2
  nlinarith

/-- Trivial upper bound `S₄(c) ≤ B_+² V_+` (used to prune even `k` with `U_lb(k)² / k > B_+² V_+`). -/
lemma S4c_le_B_hi_sq_mul_V_hi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {B_hi V_hi : ℝ} (hcap : ∀ j, |a j| ≤ B_hi) (hV : ∑ j : ι, a j ^ 2 ≤ V_hi) :
    pow_sum a 4 ≤ B_hi ^ 2 * V_hi := by
  unfold pow_sum
  calc ∑ j : ι, a j ^ 4
      = ∑ j : ι, a j ^ 2 * a j ^ 2 := Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j : ι, B_hi ^ 2 * a j ^ 2 := Finset.sum_le_sum fun j _ => by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs (a j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcap j) 2
    _ = B_hi ^ 2 * ∑ j : ι, a j ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ B_hi ^ 2 * V_hi := mul_le_mul_of_nonneg_left hV (sq_nonneg B_hi)

/-- **Complete Proposition 4.2 Soundness Theorem (`certify_cos2pi_d0_arb`):**
Given a section `S : FourierSection ι` in box `[B_lo, B_hi] × [V_lo, V_hi]` with `B_hi < 3/4`
and `P_min = cos2piPmin B_lo V_lo > 0`:
- If `exp(-2π² V_lo) < P_min` (excluding `k = 0`), and
- For every even `k ≥ 2` with `k / 16 < V_hi`, a witness `U_lb k ≥ 0` certifies either:
  (a) exclusion of `k` (`∀ U ∈ Ioc (k/16) (min V_hi (k B_hi²)), G_k V_lo k U < P_min`), or
  (b) lower bound `∀ U ∈ Ioc (k/16) (min (U_lb k) (min V_hi (k B_hi²))), G_k V_lo k U < P_min`
      together with either pruning `(U_lb k)² / k > B_hi² V_hi` or `s4_min ≤ (U_lb k)² / k`,
then `s4_min ≤ S.S4c` (and in particular, if every even `k ≥ 2` is excluded or pruned,
taking any `s4_min > B_hi² V_hi` yields `False`, i.e., **box exclusion**!). -/
theorem cos2pi_certify_S4 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_lo B_hi V_lo V_hi s4_min : ℝ}
    (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi) (hB34 : B_hi < 3 / 4)
    (hVlo : V_lo ≤ S.v) (hVhi : S.v ≤ V_hi)
    (hPmin : 0 < cos2piPmin B_lo V_lo)
    (hk0 : Real.exp (-(2 * Real.pi ^ 2 * V_lo)) < cos2piPmin B_lo V_lo)
    (heven_cert : ∀ k : ℕ, Even k → 2 ≤ k → (k : ℝ) / 16 < V_hi →
      (∀ U ∈ Ioc ((k : ℝ) / 16) (min V_hi ((k : ℝ) * B_hi ^ 2)),
          G_k V_lo k U < cos2piPmin B_lo V_lo) ∨
      ∃ U_lb : ℝ, 0 ≤ U_lb ∧
        (∀ U ∈ Ioc ((k : ℝ) / 16) (min U_lb (min V_hi ((k : ℝ) * B_hi ^ 2))),
            G_k V_lo k U < cos2piPmin B_lo V_lo) ∧
        (B_hi ^ 2 * V_hi < U_lb ^ 2 / (k : ℝ) ∨ s4_min ≤ U_lb ^ 2 / (k : ℝ))) :
    s4_min ≤ S.S4c := by
  have hcap : ∀ j : ι, |S.a j| ≤ B_hi := fun j => by
    rw [abs_of_nonneg (S.a_nonneg j)]; exact (S.a_le_β j).trans hBhi
  have hprod_ge := cos2pi_prod_ge_Pmin S hBlo hVlo
  have hprod_pos : 0 < ∏ j : ι, Real.cos (2 * Real.pi * S.a j) := hPmin.trans_le hprod_ge
  set A : Finset ι := Finset.univ.filter (fun j : ι => 1 / 4 < |S.a j|)
  have hA_even : Even A.card :=
    cos2pi_large_card_even S.a (fun j => (hcap j).trans_lt hB34) hprod_pos
  rcases Nat.eq_zero_or_pos A.card with hk_zero | hk_pos
  · -- Case `k = 0`: contradicts `hk0`!
    have hsmall : ∀ j : ι, |S.a j| ≤ 1 / 4 := fun j => by
      have hA_empty : A = ∅ := Finset.card_eq_zero.mp hk_zero
      by_contra hlt
      push Not at hlt
      have : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
      rw [hA_empty] at this; exact Finset.notMem_empty j this
    have hle := prod_cos2pi_le_exp_of_k_zero S.a hVlo hsmall
    linarith
  · -- Case `k ≥ 2` even:
    have hk_ge2 : 2 ≤ A.card := by
      rcases hA_even with ⟨m, hm⟩
      omega
    obtain ⟨hU_lo, hU_hi, hGk⟩ := prod_cos2pi_le_Gk S.a hB34 hcap hVlo hVhi hA_even hk_pos
    set U := ∑ j ∈ A, S.a j ^ 2
    have hk_lt_Vhi : (A.card : ℝ) / 16 < V_hi := hU_lo.trans_le (hU_hi.trans (min_le_left _ _))
    rcases heven_cert A.card hA_even hk_ge2 hk_lt_Vhi with hexcl | ⟨U_lb, hUlb0, hbelow, hprune_or_lb⟩
    · have hlt := hexcl U ⟨hU_lo, hU_hi⟩
      linarith
    · have hU_ge_lb : U_lb ≤ U := by
        by_contra hlt
        push Not at hlt
        have hlt_G := hbelow U ⟨hU_lo, le_min hlt.le hU_hi⟩
        linarith
      have hS4_ge : U_lb ^ 2 / (A.card : ℝ) ≤ S.S4c :=
        S4c_ge_U_lb_sq_div_k S.a A hk_pos hUlb0 hU_ge_lb
      rcases hprune_or_lb with hprune | hlb
      · have hS4_le := S4c_le_B_hi_sq_mul_V_hi S.a hcap hVhi
        unfold FourierSection.S4c at hS4_ge
        linarith
      · exact hlb.trans hS4_ge

/-- Box-exclusion specialization of Proposition 4.2: if every even `k ≥ 2` with `k/16 < V_+` is
either excluded by `G_k < P_min` or pruned by `U_lb(k)² / k > B_+² V_+`, no section `S` exists. -/
theorem cos2pi_box_exclude {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_lo B_hi V_lo V_hi : ℝ}
    (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi) (hB34 : B_hi < 3 / 4)
    (hVlo : V_lo ≤ S.v) (hVhi : S.v ≤ V_hi)
    (hPmin : 0 < cos2piPmin B_lo V_lo)
    (hk0 : Real.exp (-(2 * Real.pi ^ 2 * V_lo)) < cos2piPmin B_lo V_lo)
    (heven_excl : ∀ k : ℕ, Even k → 2 ≤ k → (k : ℝ) / 16 < V_hi →
      (∀ U ∈ Ioc ((k : ℝ) / 16) (min V_hi ((k : ℝ) * B_hi ^ 2)),
          G_k V_lo k U < cos2piPmin B_lo V_lo) ∨
      ∃ U_lb : ℝ, 0 ≤ U_lb ∧
        (∀ U ∈ Ioc ((k : ℝ) / 16) (min U_lb (min V_hi ((k : ℝ) * B_hi ^ 2))),
            G_k V_lo k U < cos2piPmin B_lo V_lo) ∧
        B_hi ^ 2 * V_hi < U_lb ^ 2 / (k : ℝ)) :
    False := by
  have hcap : ∀ j : ι, |S.a j| ≤ B_hi := fun j => by
    rw [abs_of_nonneg (S.a_nonneg j)]; exact (S.a_le_β j).trans hBhi
  have hS4_ge := cos2pi_certify_S4 S hBlo hBhi hB34 hVlo hVhi hPmin hk0 (s4_min := B_hi ^ 2 * V_hi + 1)
    (fun k hev hk2 hlt => (heven_excl k hev hk2 hlt).imp id fun ⟨U_lb, h0, hb, hp⟩ => ⟨U_lb, h0, hb, Or.inl hp⟩)
  have hS4_le := S4c_le_B_hi_sq_mul_V_hi S.a hcap hVhi
  unfold FourierSection.S4c at hS4_ge
  linarith

/-- Helper to certify `G_k V_lo k U < P_min` on all of `(k/16, U_max]` using the 3-region checks
from `certify_cos2pi_d0_arb` (Region 1 right endpoint, Region 2 finite panels, Region 3 left endpoint). -/
theorem cos2pi_three_region_exclude {V_lo B_hi U_max P_min : ℝ} {k : ℕ}
    (hk : 0 < k) (hB34 : B_hi < 3 / 4) (hB0 : 0 ≤ B_hi)
    (hUmax_le : U_max ≤ (k : ℝ) * B_hi ^ 2)
    (hreg1 : (k : ℝ) / 16 < min ((k : ℝ) / 4) U_max →
      G_k V_lo k (min ((k : ℝ) / 4) U_max) < P_min)
    (hreg2 : ∀ U ∈ Ioc ((k : ℝ) / 4) (min V_lo U_max), G_k V_lo k U < P_min)
    (hreg3 : max ((k : ℝ) / 4) V_lo ≤ U_max →
      G_k V_lo k (max ((k : ℝ) / 4) V_lo) < P_min) :
    ∀ U ∈ Ioc ((k : ℝ) / 16) U_max, G_k V_lo k U < P_min := by
  intro U hU
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hB2 : B_hi ^ 2 < 9 / 16 := by nlinarith
  have hUmax_lt : U_max < 9 * (k : ℝ) / 16 := by nlinarith
  rcases le_or_gt U ((k : ℝ) / 4) with h1 | h1
  · have hm : U ≤ min ((k : ℝ) / 4) U_max := le_min h1 hU.2
    have hlt16 : (k : ℝ) / 16 < min ((k : ℝ) / 4) U_max := hU.1.trans_le hm
    have hmono := (G_k_strictMonoOn_region1 V_lo hk).monotoneOn
      ⟨hU.1, h1⟩ ⟨hlt16, min_le_left _ _⟩ hm
    exact hmono.trans_lt (hreg1 hlt16)
  · rcases le_or_gt U V_lo with h2 | h2
    · exact hreg2 U ⟨h1, le_min h2 hU.2⟩
    · have hge : max ((k : ℝ) / 4) V_lo ≤ U := max_le h1.le h2.le
      have hanti := (G_k_strictAntiOn_region3 V_lo hk).antitoneOn
        ⟨le_rfl, hge.trans_lt (hU.2.trans_lt hUmax_lt)⟩
        ⟨hge, hU.2.trans_lt hUmax_lt⟩ hge
      exact hanti.trans_lt (hreg3 (hge.trans hU.2))

end YuQ9.Fourier


