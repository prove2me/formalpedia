-- Prove2me | Definitions.hex_b2.hex_5e.Def_XQ9H04
-- name    : XQ9H04
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T14:52:55.768639+00:00
-- url     : https://prove2.me/theorems/b25ede31-3b28-5d8c-9eca-90502d9d9116

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Definitions.hex_0e.hex_ed.Def_YuHalf_C2002
import Definitions.hex_58.hex_4f.Def_YuHalf_C2003
import Definitions.hex_9a.hex_20.Def_YuHalf_C2006
import Definitions.hex_23.hex_fd.Def_YuHalf_C2009
import Definitions.hex_1b.hex_38.Def_XQ9H02

/-! upstream: YuQ9.Tails.EP3 -/
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Tails.EP3`: Exact Cubic Eaton–Pinelis Rademacher Tail Bounds (Section 5.4)

Proves the cubic Eaton–Pinelis theorem (Eaton 1970, Pinelis 1994 Theorem 2.5, Section 5.4 of
`refs/yu_q9_end_to_end_proof.tex` and `ep3_rhs_arb` in `exact_q9.py`) cleanly via 1-coordinate
Lindeberg replacement:

1. **1D Gaussian truncated moments** (`ep3GaussFn`, `ep3GaussFn_deriv_nonneg`):
   `F(u) := E[(u + Z)_+³] = (u³ + 3 u) Φ(u) + (u² + 2) φ(u)` satisfies
   `F'(u) = 3 (u² + 1) Φ(u) + 3 u φ(u) = 3 E[(u + Z)_+²] ≥ 0`,
   `F''(u) = 6 u Φ(u) + 6 φ(u)`, `F'''(u) = 6 Φ(u)`.
2. **1-coordinate Lindeberg replacement (`one_coord_ep3_unit`, `one_coord_ep3`)**:
   `g(u) := F(u) - ((u + 1)_+³ + (u - 1)_+³)/2` is even, nonnegative on `(-∞, -1]`, and on
   `[-1, 0]` has `g'''(u) = 6 Φ(u) - 3 ≤ 0`, so `g'` is concave on `[-1, 0]` with
   `g'(-1) = F'(-1) ≥ 0` and `g'(0) = 0`, whence `g' ≥ 0` and `g(u) ≥ g(-1) = F(-1) ≥ 0`.
3. **Full `m`-coordinate telescoping (`ep3_shifted`, `ep3_one_sided`, `ep3_one_sided_closed_form`)**:
   via `QStab.HC.cube_induction` and 2D Gaussian rotation (`gaussExpect_linear_comb`), for any
   Rademacher sum `Y = ∑ a_i x_i` with `v = ∑ a_i²`:
   `E[(Y - t)_+³] ≤ E[(√v · Z - t)_+³] = v √v ((u² + 2) φ(u) - u (u² + 3) Φ(-u))` (`u = t / √v`).
4. **Symmetric `(|Y| - t)_+³` box-uniform bound (`ep3_abs`, `ep3_abs_box`, `ep3_abs_zero`)**:
   for `t ≥ 0` and `v ≤ V_hi` (`V_hi > 0`),
   `E[(|Y| - t)_+³] ≤ 2 V_hi √V_hi ((u² + 2) φ(u) - u (u² + 3) Φ(-u))` (`u = t / √V_hi`).
-/

namespace YuQ9.Tails

open MeasureTheory Set Filter Finset QStab QStab.HC
open scoped Topology

/-! ## 1. 1D Gaussian Truncated Cubic Moment and Derivatives -/

/-- Closed form for `E[(u + Z)_+³] = (u³ + 3 u) Φ(u) + (u² + 2) φ(u)`. -/
noncomputable def ep3GaussFn (u : ℝ) : ℝ :=
  (u ^ 3 + 3 * u) * stdNormalCdf u + (u ^ 2 + 2) * stdNormalPdf u

/-- First derivative `F'(u) = 3 (u² + 1) Φ(u) + 3 u φ(u) = 3 E[(u + Z)_+²]`. -/
noncomputable def ep3GaussFn' (u : ℝ) : ℝ :=
  3 * (u ^ 2 + 1) * stdNormalCdf u + 3 * u * stdNormalPdf u

/-- Second derivative `F''(u) = 6 u Φ(u) + 6 φ(u)`. -/
noncomputable def ep3GaussFn'' (u : ℝ) : ℝ :=
  6 * u * stdNormalCdf u + 6 * stdNormalPdf u

lemma ep3GaussFn_eq_integral (u : ℝ) :
    ep3GaussFn u = ∫ z : ℝ, (max (u + z) 0) ^ 3 * stdNormalPdf z :=
  (gaussExpect_posPart_cube u).symm

lemma ep3GaussFn_nonneg (u : ℝ) : 0 ≤ ep3GaussFn u := by
  rw [ep3GaussFn_eq_integral]
  exact integral_nonneg fun z => mul_nonneg (pow_nonneg (le_max_right _ _) 3) (stdNormalPdf_nonneg z)

lemma hasDerivAt_ep3GaussFn (u : ℝ) : HasDerivAt ep3GaussFn (ep3GaussFn' u) u := by
  unfold ep3GaussFn ep3GaussFn'
  have hp1 : HasDerivAt (fun t : ℝ => t ^ 3 + 3 * t) (3 * u ^ 2 + 3) u := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * u ^ 2) u := by simpa using hasDerivAt_pow 3 u
    have h2 : HasDerivAt (fun t : ℝ => 3 * t) 3 u := by simpa using (hasDerivAt_id u).const_mul 3
    exact h1.add h2
  have hp2 : HasDerivAt (fun t : ℝ => t ^ 2 + 2) (2 * u) u := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    exact (h1.add (hasDerivAt_const u 2)).congr_deriv (by ring)
  have h := (hp1.mul (hasDerivAt_stdNormalCdf u)).add (hp2.mul (hasDerivAt_stdNormalPdf u))
  exact h.congr_deriv (by ring)

lemma hasDerivAt_ep3GaussFn' (u : ℝ) : HasDerivAt ep3GaussFn' (ep3GaussFn'' u) u := by
  unfold ep3GaussFn' ep3GaussFn''
  have hp1 : HasDerivAt (fun t : ℝ => 3 * (t ^ 2 + 1)) (6 * u) u := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    exact ((h1.add (hasDerivAt_const u 1)).const_mul 3).congr_deriv (by ring)
  have hp2 : HasDerivAt (fun t : ℝ => 3 * t) 3 u := by simpa using (hasDerivAt_id u).const_mul 3
  have h := (hp1.mul (hasDerivAt_stdNormalCdf u)).add (hp2.mul (hasDerivAt_stdNormalPdf u))
  exact h.congr_deriv (by ring)

lemma hasDerivAt_ep3GaussFn'' (u : ℝ) : HasDerivAt ep3GaussFn'' (6 * stdNormalCdf u) u := by
  unfold ep3GaussFn''
  have hp1 : HasDerivAt (fun t : ℝ => 6 * t) 6 u := by simpa using (hasDerivAt_id u).const_mul 6
  have h := (hp1.mul (hasDerivAt_stdNormalCdf u)).add ((hasDerivAt_stdNormalPdf u).const_mul 6)
  exact h.congr_deriv (by ring)

/-- `ep3GaussFn' u = 3 ∫_{z > -u} (u + z)² φ(z) dz ≥ 0` for all `u : ℝ`. -/
lemma ep3GaussFn'_nonneg (u : ℝ) : 0 ≤ ep3GaussFn' u := by
  let H : ℝ → ℝ := fun z => -(z + 2 * u) * stdNormalPdf z + (u ^ 2 + 1) * stdNormalCdf z
  have hH' : ∀ z ∈ Ici (-u), HasDerivAt H ((u + z) ^ 2 * stdNormalPdf z) z := by
    intro z _
    have hp : HasDerivAt (fun t : ℝ => -(t + 2 * u)) (-1) z :=
      (((hasDerivAt_id z).add (hasDerivAt_const z (2 * u))).neg).congr_deriv (by ring)
    exact ((hp.mul (hasDerivAt_stdNormalPdf z)).add
      ((hasDerivAt_stdNormalCdf z).const_mul (u ^ 2 + 1))).congr_deriv (by ring)
  have hH_top : Tendsto H atTop (𝓝 (u ^ 2 + 1)) := by
    have hpoly : Tendsto (fun z : ℝ => -(z + 2 * u) * stdNormalPdf z) atTop (𝓝 0) := by
      have ht1 := (tendsto_pow_mul_exp_neg_mul_sq_atTop 1 (b := (1 / 2 : ℝ)) (by norm_num)).const_mul
        (-(1 / Real.sqrt (2 * Real.pi)))
      have ht0 := (tendsto_pow_mul_exp_neg_mul_sq_atTop 0 (b := (1 / 2 : ℝ)) (by norm_num)).const_mul
        (-(2 * u / Real.sqrt (2 * Real.pi)))
      have hsum := ht1.add ht0
      simp only [mul_zero, add_zero] at hsum
      refine hsum.congr fun z => ?_
      unfold stdNormalPdf
      have harg : -(1 / 2 : ℝ) * z ^ 2 = -(z ^ 2) / 2 := by ring
      rw [harg]; ring
    have hcdf : Tendsto (fun z : ℝ => (u ^ 2 + 1) * stdNormalCdf z) atTop (𝓝 (u ^ 2 + 1)) := by
      simpa using tendsto_stdNormalCdf_atTop.const_mul (u ^ 2 + 1)
    have hsum := hpoly.add hcdf
    rw [zero_add] at hsum
    exact hsum
  have hint : IntegrableOn (fun z : ℝ => (u + z) ^ 2 * stdNormalPdf z) (Ioi (-u)) volume := by
    have hall : Integrable (fun z : ℝ => (u + z) ^ 2 * stdNormalPdf z) := by
      have h2 := integrable_pow_mul_stdNormalPdf 2
      have h1 := (integrable_pow_mul_stdNormalPdf 1).const_mul (2 * u)
      have h0 := integrable_stdNormalPdf.const_mul (u ^ 2)
      exact ((h2.add h1).add h0).congr (Eventually.of_forall fun z => by
        dsimp only [Pi.add_apply]; ring)
    exact hall.integrableOn
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hH' hint hH_top
  have hval : 3 * ∫ z in Ioi (-u), (u + z) ^ 2 * stdNormalPdf z = ep3GaussFn' u := by
    rw [hftc]; dsimp [H]; rw [stdNormalPdf_neg, stdNormalCdf_neg]; unfold ep3GaussFn'; ring
  rw [← hval]
  exact mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioi fun z _ =>
    mul_nonneg (sq_nonneg _) (stdNormalPdf_nonneg z))

/-! ## 2. 1-Coordinate Lindeberg Replacement Lemma -/

/-- Unit-scale 1D Eaton–Pinelis inequality:
`((u + 1)_+³ + (u - 1)_+³) / 2 ≤ E[(u + Z)_+³]` for every `u : ℝ`. -/
theorem one_coord_ep3_unit (u : ℝ) :
    ((max (u + 1) 0) ^ 3 + (max (u - 1) 0) ^ 3) / 2 ≤ ep3GaussFn u := by
  -- Define the gap `g(u) := F(u) - R(u)` and show `g` is even.
  let R : ℝ → ℝ := fun t => ((max (t + 1) 0) ^ 3 + (max (t - 1) 0) ^ 3) / 2
  let g : ℝ → ℝ := fun t => ep3GaussFn t - R t
  have hF_odd : ∀ t : ℝ, ep3GaussFn t - ep3GaussFn (-t) = t ^ 3 + 3 * t := by
    intro t; unfold ep3GaussFn; rw [stdNormalCdf_neg, stdNormalPdf_neg]; ring
  have hR_odd : ∀ t : ℝ, R t - R (-t) = t ^ 3 + 3 * t := by
    intro t; dsimp [R]
    rcases le_total t (-1) with h1 | h1
    · rw [max_eq_right (by linarith : t + 1 ≤ 0), max_eq_right (by linarith : t - 1 ≤ 0),
        max_eq_left (by linarith : 0 ≤ -t + 1), max_eq_left (by linarith : 0 ≤ -t - 1)]; ring
    · rcases le_total t 1 with h2 | h2
      · rw [max_eq_left (by linarith : 0 ≤ t + 1), max_eq_right (by linarith : t - 1 ≤ 0),
          max_eq_left (by linarith : 0 ≤ -t + 1), max_eq_right (by linarith : -t - 1 ≤ 0)]; ring
      · rw [max_eq_left (by linarith : 0 ≤ t + 1), max_eq_left (by linarith : 0 ≤ t - 1),
          max_eq_right (by linarith : -t + 1 ≤ 0), max_eq_right (by linarith : -t - 1 ≤ 0)]; ring
  have hg_even : ∀ t : ℝ, g (-t) = g t := fun t => by
    dsimp [g]; linarith [hF_odd t, hR_odd t]
  -- Prove `g(t) ≥ 0` for all `t ≤ 0`.
  have hg_nonpos : ∀ t : ℝ, t ≤ 0 → 0 ≤ g t := by
    intro t ht
    rcases le_or_gt t (-1) with h1 | h1
    · dsimp [g, R]
      rw [max_eq_right (by linarith : t + 1 ≤ 0), max_eq_right (by linarith : t - 1 ≤ 0)]
      simpa using ep3GaussFn_nonneg t
    · -- On `t ∈ [-1, 0]`, `g(t) = h(t) := F(t) - (t + 1)³ / 2`.
      let h : ℝ → ℝ := fun x => ep3GaussFn x - (x + 1) ^ 3 / 2
      let h' : ℝ → ℝ := fun x => ep3GaussFn' x - (3 / 2 : ℝ) * (x + 1) ^ 2
      let h'' : ℝ → ℝ := fun x => ep3GaussFn'' x - 3 * (x + 1)
      have hh_deriv : ∀ x : ℝ, HasDerivAt h (h' x) x := fun x => by
        dsimp [h, h']
        have hp : HasDerivAt (fun z : ℝ => (z + 1) ^ 3 / 2) ((3 / 2 : ℝ) * (x + 1) ^ 2) x := by
          have hadd : HasDerivAt (fun z : ℝ => z + 1) 1 x :=
            ((hasDerivAt_id x).add (hasDerivAt_const x 1)).congr_deriv (by ring)
          have hpow := (hasDerivAt_pow 3 (x + 1)).comp x hadd
          exact (hpow.div_const 2).congr_deriv (by ring)
        exact (hasDerivAt_ep3GaussFn x).sub hp
      have hh'_deriv : ∀ x : ℝ, HasDerivAt h' (h'' x) x := fun x => by
        dsimp [h', h'']
        have hp : HasDerivAt (fun z : ℝ => (3 / 2 : ℝ) * (z + 1) ^ 2) (3 * (x + 1)) x := by
          have hadd : HasDerivAt (fun z : ℝ => z + 1) 1 x :=
            ((hasDerivAt_id x).add (hasDerivAt_const x 1)).congr_deriv (by ring)
          have hpow := (hasDerivAt_pow 2 (x + 1)).comp x hadd
          exact (hpow.const_mul (3 / 2 : ℝ)).congr_deriv (by ring)
        exact (hasDerivAt_ep3GaussFn' x).sub hp
      have hh''_deriv : ∀ x : ℝ, HasDerivAt h'' (6 * stdNormalCdf x - 3) x := fun x => by
        dsimp [h'']
        have hp : HasDerivAt (fun z : ℝ => 3 * (z + 1)) 3 x :=
          (((hasDerivAt_id x).add (hasDerivAt_const x 1)).const_mul 3).congr_deriv (by ring)
        exact (hasDerivAt_ep3GaussFn'' x).sub hp
      -- `h'''(x) = 6 Φ(x) - 3 ≤ 0` on `[-1, 0]` ⇒ `h''` is antitone ⇒ `h'` is concave on `[-1, 0]`.
      have hh''_anti : AntitoneOn h'' (Set.Icc (-1 : ℝ) 0) :=
        antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0)
          (continuous_iff_continuousAt.mpr fun x => (hh''_deriv x).continuousAt).continuousOn
          (fun x _ => (hh''_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [interior_Icc] at hx
            rw [(hh''_deriv x).deriv]
            linarith [stdNormalCdf_le_half hx.2.le])
      have hh'_deriv_anti : AntitoneOn (deriv h') (interior (Set.Icc (-1 : ℝ) 0)) := by
        intro x hx y hy hxy
        rw [interior_Icc] at hx hy
        rw [(hh'_deriv x).deriv, (hh'_deriv y).deriv]
        exact hh''_anti ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy
      have hh'_conc : ConcaveOn ℝ (Set.Icc (-1 : ℝ) 0) h' :=
        hh'_deriv_anti.concaveOn_of_deriv (convex_Icc (-1) 0)
          (continuous_iff_continuousAt.mpr fun x => (hh'_deriv x).continuousAt).continuousOn
          (fun x _ => (hh'_deriv x).differentiableAt.differentiableWithinAt)
      -- `h'(-1) ≥ 0` and `h'(0) = 0` ⇒ `h'(x) ≥ 0` for all `x ∈ [-1, 0]`.
      have hh'_m1 : 0 ≤ h' (-1) := by
        dsimp [h']; norm_num; exact ep3GaussFn'_nonneg (-1)
      have hh'_0 : h' 0 = 0 := by
        dsimp [h', ep3GaussFn']; rw [stdNormalCdf_zero]; ring
      have hh'_nonneg : ∀ x ∈ Set.Icc (-1 : ℝ) 0, 0 ≤ h' x := by
        intro x hx
        have hc := hh'_conc.2 (⟨le_rfl, by norm_num⟩ : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 0)
          (⟨by norm_num, le_rfl⟩ : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 0)
          (by linarith [hx.2] : 0 ≤ -x) (by linarith [hx.1] : 0 ≤ 1 + x) (by ring)
        simp only [smul_eq_mul, hh'_0, mul_zero, add_zero, mul_neg_one, neg_neg] at hc
        exact (mul_nonneg (by linarith [hx.2]) hh'_m1).trans hc
      -- Hence `h` is monotone on `[-1, 0]`, so `h(t) ≥ h(-1) = F(-1) ≥ 0`.
      have hh_mono : MonotoneOn h (Icc (-1 : ℝ) 0) :=
        monotoneOn_of_deriv_nonneg (convex_Icc (-1) 0)
          (continuous_iff_continuousAt.mpr fun x => (hh_deriv x).continuousAt).continuousOn
          (fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [interior_Icc] at hx
            rw [(hh_deriv x).deriv]
            exact hh'_nonneg x ⟨hx.1.le, hx.2.le⟩)
      have hgm1 : 0 ≤ h (-1) := by
        dsimp [h]; norm_num; exact ep3GaussFn_nonneg (-1)
      have hht : h (-1) ≤ h t := hh_mono ⟨le_rfl, by norm_num⟩ ⟨h1.le, ht⟩ h1.le
      have hgeq : g t = h t := by
        dsimp [g, R, h]
        rw [max_eq_left (by linarith : 0 ≤ t + 1), max_eq_right (by linarith : t - 1 ≤ 0)]
        ring
      linarith
  have hg_all : 0 ≤ g u := by
    rcases le_total u 0 with hu | hu
    · exact hg_nonpos u hu
    · rw [← hg_even u]; exact hg_nonpos (-u) (by linarith)
  dsimp [g, R] at hg_all
  linarith

/-- Scaled 1-coordinate Lindeberg replacement lemma:
for any `u, a : ℝ`, `((u + a)_+³ + (u - a)_+³) / 2 ≤ ∫ z, (u + a z)_+³ φ(z) dz`. -/
theorem one_coord_ep3 (u a : ℝ) :
    ((max (u + a) 0) ^ 3 + (max (u - a) 0) ^ 3) / 2 ≤
      ∫ z : ℝ, (max (u + a * z) 0) ^ 3 * stdNormalPdf z := by
  -- Reduce to `0 ≤ a` using symmetry `z ↦ -z` of `φ`.
  suffices hpos : ∀ (u' a' : ℝ), 0 ≤ a' →
      ((max (u' + a') 0) ^ 3 + (max (u' - a') 0) ^ 3) / 2 ≤
        ∫ z : ℝ, (max (u' + a' * z) 0) ^ 3 * stdNormalPdf z by
    rcases le_total 0 a with ha | ha
    · exact hpos u a ha
    · have h1 := hpos u (-a) (by linarith)
      have hneg := integral_neg_eq_self
        (fun z : ℝ => (max (u + a * z) 0) ^ 3 * stdNormalPdf z) volume
      rw [← hneg]
      have hrew : (fun z : ℝ => (max (u + a * (-z)) 0) ^ 3 * stdNormalPdf (-z)) =
          fun z => (max (u + (-a) * z) 0) ^ 3 * stdNormalPdf z := by
        funext z; rw [stdNormalPdf_neg]; congr 3; ring
      rw [hrew]
      have hlhs : ((max (u + a) 0) ^ 3 + (max (u - a) 0) ^ 3) / 2 =
          ((max (u + -a) 0) ^ 3 + (max (u - -a) 0) ^ 3) / 2 := by
        have h1' : u + -a = u - a := by ring
        have h2' : u - -a = u + a := by ring
        rw [h1', h2']; ring
      rw [hlhs]; exact h1
  intro u' a' ha'
  rcases eq_or_lt_of_le ha' with rfl | ha_pos
  · simp only [add_zero, sub_zero, zero_mul, integral_const_mul, integral_stdNormalPdf, mul_one]
    linarith
  · have hscale : ∀ t : ℝ, max (u' + a' * t) 0 = a' * max (u' / a' + t) 0 := fun t => by
      rw [mul_max_of_nonneg _ _ ha_pos.le, mul_zero, mul_add, mul_div_cancel₀ u' ha_pos.ne']
    have hL1 : max (u' + a') 0 = a' * max (u' / a' + 1) 0 := by simpa using hscale 1
    have hL2 : max (u' - a') 0 = a' * max (u' / a' - 1) 0 := by
      have := hscale (-1); simpa [sub_eq_add_neg] using this
    rw [hL1, hL2]
    have hR : (fun z : ℝ => (max (u' + a' * z) 0) ^ 3 * stdNormalPdf z) =
        fun z => a' ^ 3 * ((max (u' / a' + z) 0) ^ 3 * stdNormalPdf z) := by
      funext z; rw [hscale z, mul_pow]; ring
    rw [hR, integral_const_mul, ← ep3GaussFn_eq_integral]
    have hunit := one_coord_ep3_unit (u' / a')
    have hmul := mul_le_mul_of_nonneg_left hunit (pow_nonneg ha_pos.le 3)
    linarith [mul_pow a' (max (u' / a' + 1) 0) 3, mul_pow a' (max (u' / a' - 1) 0) 3]

/-! ## 3. Full `m`-Coordinate Eaton–Pinelis Theorem (`cube_induction`) -/

private lemma integrable_max_cube_mul_stdNormalPdf (u s : ℝ) :
    Integrable (fun z : ℝ => (max (u + s * z) 0) ^ 3 * stdNormalPdf z) := by
  have hdom : Integrable (fun z : ℝ => (8 * |u| ^ 3 + 8 * |s| ^ 3 * (1 + z ^ 4)) * stdNormalPdf z) := by
    have h0 := integrable_stdNormalPdf.const_mul (8 * |u| ^ 3 + 8 * |s| ^ 3)
    have h4 := (integrable_pow_mul_stdNormalPdf 4).const_mul (8 * |s| ^ 3)
    exact (h0.add h4).congr (Eventually.of_forall fun z => by dsimp only [Pi.add_apply]; ring)
  refine hdom.mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPdf_pos z)]
  apply mul_le_mul_of_nonneg_right _ (stdNormalPdf_nonneg z)
  have hmax : 0 ≤ max (u + s * z) 0 := le_max_right _ _
  rw [abs_of_nonneg (pow_nonneg hmax 3)]
  have hmle : max (u + s * z) 0 ≤ |u| + |s| * |z| := by
    apply max_le _ (by positivity)
    calc u + s * z ≤ |u| + |s * z| := add_le_add (le_abs_self u) (le_abs_self _)
      _ = |u| + |s| * |z| := by rw [abs_mul]
  have hcube : (max (u + s * z) 0) ^ 3 ≤ (|u| + |s| * |z|) ^ 3 := pow_le_pow_left₀ hmax hmle 3
  have h3 : (|u| + |s| * |z|) ^ 3 ≤ 8 * |u| ^ 3 + 8 * (|s| * |z|) ^ 3 := by
    have ha : 0 ≤ |u| := abs_nonneg u
    have hb : 0 ≤ |s| * |z| := by positivity
    rcases le_total |u| (|s| * |z|) with h | h
    · have : (|u| + |s| * |z|) ^ 3 ≤ (2 * (|s| * |z|)) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      nlinarith [pow_nonneg ha 3]
    · have : (|u| + |s| * |z|) ^ 3 ≤ (2 * |u|) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      nlinarith [pow_nonneg hb 3]
  have hz3 : |z| ^ 3 ≤ 1 + z ^ 4 := by
    rcases le_or_gt |z| 1 with h1 | h1
    · have : |z| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg z) h1
      linarith [pow_nonneg (sq_nonneg z) 2]
    · have : |z| ^ 3 ≤ |z| ^ 4 := calc
          |z| ^ 3 = |z| ^ 3 * 1 := (mul_one _).symm
        _ ≤ |z| ^ 3 * |z| := mul_le_mul_of_nonneg_left h1.le (by positivity)
        _ = |z| ^ 4 := by ring
      have h4 : |z| ^ 4 = z ^ 4 := by
        calc |z| ^ 4 = (|z| ^ 2) ^ 2 := by ring
          _ = (z ^ 2) ^ 2 := by rw [sq_abs]
          _ = z ^ 4 := by ring
      linarith
  rw [mul_pow] at h3
  have hmul : |s| ^ 3 * |z| ^ 3 ≤ |s| ^ 3 * (1 + z ^ 4) :=
    mul_le_mul_of_nonneg_left hz3 (pow_nonneg (abs_nonneg s) 3)
  linarith

/-- **Shifted Cubic Eaton–Pinelis Bound:**
For any finite index type `ι`, weights `a : ι → ℝ`, and `u : ℝ`,
`E[(u + Y)_+³] ≤ E[(u + √v · Z)_+³]` where `Y = radSum a` and `v = ∑ a_i²`. -/
theorem ep3_shifted {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (u : ℝ) :
    E (fun x => (max (u + radSum a x) 0) ^ 3) ≤
      ∫ z : ℝ, (max (u + Real.sqrt (pow_sum a 2) * z) 0) ^ 3 * stdNormalPdf z := by
  revert a u
  refine cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ (a : α → ℝ) (u : ℝ),
      E (fun x => (max (u + radSum a x) 0) ^ 3) ≤
        ∫ z : ℝ, (max (u + Real.sqrt (pow_sum a 2) * z) 0) ^ 3 * stdNormalPdf z) ?_ ?_ ?_ ι
  · intro α β _ _ _ _ e hα a u
    have h1 := hα (a ∘ e) u
    have hrad : ∀ x : α → Bool, radSum (a ∘ e) x = radSum a (x ∘ e.symm) := fun x => by
      unfold radSum; exact Fintype.sum_equiv e _ _ fun i => by simp
    have hpow : pow_sum (a ∘ e) 2 = pow_sum a 2 := by
      unfold pow_sum; exact Fintype.sum_equiv e _ _ fun i => by simp
    simp_rw [hrad] at h1
    rw [E_comp_equiv e (fun y => (max (u + radSum a y) 0) ^ 3), hpow] at h1
    exact h1
  · intro α _ _ _ a u
    let x₀ : α → Bool := fun i => IsEmpty.elim ‹IsEmpty α› i
    rw [E_of_isEmpty _ x₀]
    simp only [radSum, pow_sum, Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero,
      zero_mul, add_zero, integral_const_mul, integral_stdNormalPdf, mul_one, le_rfl]
  · intro α _ _ ih a u
    set b : α → ℝ := fun i => a (some i)
    set c : ℝ := a none
    set v' : ℝ := pow_sum b 2
    have hv'_nn : 0 ≤ v' := pow_sum_two_nonneg b
    have hv_eq : pow_sum a 2 = v' + c ^ 2 := by
      unfold v' pow_sum; rw [Fintype.sum_option]; dsimp [b, c]; ring
    -- Step 1: Split expectation on `Option α` and apply IH to both branches.
    rw [E_option]
    have hT : (fun x : α → Bool => (max (u + radSum a (ocons true x)) 0) ^ 3) =
        fun x => (max ((u + c) + radSum b x) 0) ^ 3 := by
      funext x
      have harg : u + radSum a (ocons true x) = (u + c) + radSum b x := by
        rw [radSum_ocons]; simp [sgn, b, c]; ring
      rw [harg]
    have hF : (fun x : α → Bool => (max (u + radSum a (ocons false x)) 0) ^ 3) =
        fun x => (max ((u - c) + radSum b x) 0) ^ 3 := by
      funext x
      have harg : u + radSum a (ocons false x) = (u - c) + radSum b x := by
        rw [radSum_ocons]; simp [sgn, b, c]; ring
      rw [harg]
    rw [hT, hF]
    have h1 := ih b (u + c)
    have h2 := ih b (u - c)
    -- Combine the two Gaussian integrals into one integral over `z`.
    have hcomb :
        ((∫ z : ℝ, (max ((u + c) + Real.sqrt v' * z) 0) ^ 3 * stdNormalPdf z) +
         (∫ z : ℝ, (max ((u - c) + Real.sqrt v' * z) 0) ^ 3 * stdNormalPdf z)) / 2 =
        ∫ z : ℝ, (((max ((u + Real.sqrt v' * z) + c) 0) ^ 3 +
                   (max ((u + Real.sqrt v' * z) - c) 0) ^ 3) / 2) * stdNormalPdf z := by
      rw [← integral_add (integrable_max_cube_mul_stdNormalPdf (u + c) (Real.sqrt v'))
        (integrable_max_cube_mul_stdNormalPdf (u - c) (Real.sqrt v')), ← integral_div]
      congr 1; funext z
      have ha1 : u + c + Real.sqrt v' * z = (u + Real.sqrt v' * z) + c := by ring
      have ha2 : u - c + Real.sqrt v' * z = (u + Real.sqrt v' * z) - c := by ring
      rw [ha1, ha2]; ring
    -- Step 2: Apply 1-coordinate replacement pointwise in `z`, then rotate 2D Gaussian `(z, w)`.
    have hrot := gaussExpect_linear_comb
      (f := fun t => (max (u + t) 0) ^ 3)
      (by fun_prop)
      (C := 8 * |u| ^ 3 + 8) (by positivity)
      (fun t => by
        have hmax : 0 ≤ max (u + t) 0 := le_max_right _ _
        rw [abs_of_nonneg (pow_nonneg hmax 3)]
        have hmle : max (u + t) 0 ≤ |u| + |t| :=
          max_le (add_le_add (le_abs_self u) (le_abs_self t)) (by positivity)
        have hcube : (max (u + t) 0) ^ 3 ≤ (|u| + |t|) ^ 3 := pow_le_pow_left₀ hmax hmle 3
        have h3 : (|u| + |t|) ^ 3 ≤ 8 * |u| ^ 3 + 8 * |t| ^ 3 := by
          have ha : 0 ≤ |u| := abs_nonneg u
          have hb : 0 ≤ |t| := abs_nonneg t
          rcases le_total |u| |t| with h | h
          · have : (|u| + |t|) ^ 3 ≤ (2 * |t|) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
            nlinarith [pow_nonneg ha 3]
          · have : (|u| + |t|) ^ 3 ≤ (2 * |u|) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
            nlinarith [pow_nonneg hb 3]
        have ht3 : |t| ^ 3 ≤ 1 + t ^ 4 := by
          rcases le_or_gt |t| 1 with h1 | h1
          · have : |t| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg t) h1
            linarith [pow_nonneg (sq_nonneg t) 2]
          · have : |t| ^ 3 ≤ |t| ^ 4 := calc
                |t| ^ 3 = |t| ^ 3 * 1 := (mul_one _).symm
              _ ≤ |t| ^ 3 * |t| := mul_le_mul_of_nonneg_left h1.le (by positivity)
              _ = |t| ^ 4 := by ring
            have h4 : |t| ^ 4 = t ^ 4 := by
              calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
                _ = (t ^ 2) ^ 2 := by rw [sq_abs]
                _ = t ^ 4 := by ring
            linarith
        nlinarith [pow_nonneg (abs_nonneg u) 3, pow_nonneg (sq_nonneg t) 2])
      (Real.sqrt v') c
    have hsqrt_eq : Real.sqrt (Real.sqrt v' ^ 2 + c ^ 2) = Real.sqrt (pow_sum a 2) := by
      rw [Real.sq_sqrt hv'_nn, hv_eq]
    rw [hsqrt_eq] at hrot
    have hint_lhs : Integrable (fun z : ℝ =>
        (((max ((u + Real.sqrt v' * z) + c) 0) ^ 3 +
          (max ((u + Real.sqrt v' * z) - c) 0) ^ 3) / 2) * stdNormalPdf z) := by
      have h1' := integrable_max_cube_mul_stdNormalPdf (u + c) (Real.sqrt v')
      have h2' := integrable_max_cube_mul_stdNormalPdf (u - c) (Real.sqrt v')
      exact ((h1'.add h2').div_const 2).congr (Eventually.of_forall fun z => by
        dsimp only [Pi.add_apply]
        have ha1 : u + c + Real.sqrt v' * z = (u + Real.sqrt v' * z) + c := by ring
        have ha2 : u - c + Real.sqrt v' * z = (u + Real.sqrt v' * z) - c := by ring
        rw [ha1, ha2]; ring)
    have hint_rhs : Integrable (fun z : ℝ =>
        (∫ w : ℝ, (max (u + (Real.sqrt v' * z + c * w)) 0) ^ 3 * stdNormalPdf w) * stdNormalPdf z) := by
      have hdom : Integrable (fun z : ℝ =>
          (8 * |u| ^ 3 + 8 * (8 * (Real.sqrt v') ^ 4 * z ^ 4 + 8 * c ^ 4 * (∫ w, w ^ 4 * stdNormalPdf w) + 1)) *
            stdNormalPdf z) := by
        have h0 := integrable_stdNormalPdf.const_mul
          (8 * |u| ^ 3 + 8 * (8 * c ^ 4 * (∫ w, w ^ 4 * stdNormalPdf w) + 1))
        have h4 := (integrable_pow_mul_stdNormalPdf 4).const_mul (64 * (Real.sqrt v') ^ 4)
        exact (h0.add h4).congr (Eventually.of_forall fun z => by dsimp only [Pi.add_apply]; ring)
      have hmeas : AEStronglyMeasurable (fun z : ℝ =>
          (∫ w : ℝ, (max (u + (Real.sqrt v' * z + c * w)) 0) ^ 3 * stdNormalPdf w) * stdNormalPdf z) volume := by
        have hc_prod : Continuous (fun p : ℝ × ℝ =>
            (max (u + (Real.sqrt v' * p.1 + c * p.2)) 0) ^ 3 * stdNormalPdf p.2) := by fun_prop
        exact (hc_prod.aestronglyMeasurable.integral_prod_right').mul
          (continuous_stdNormalPdf.aestronglyMeasurable)
      refine hdom.mono' hmeas (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPdf_pos z)]
      apply mul_le_mul_of_nonneg_right _ (stdNormalPdf_nonneg z)
      have hnn : 0 ≤ ∫ w : ℝ, (max (u + (Real.sqrt v' * z + c * w)) 0) ^ 3 * stdNormalPdf w :=
        integral_nonneg fun w => mul_nonneg (pow_nonneg (le_max_right _ _) 3) (stdNormalPdf_nonneg w)
      rw [abs_of_nonneg hnn]
      have hbound_w : ∫ w : ℝ, (max (u + (Real.sqrt v' * z + c * w)) 0) ^ 3 * stdNormalPdf w ≤
          ∫ w : ℝ, (8 * |u| ^ 3 + 8 * (1 + 8 * (Real.sqrt v') ^ 4 * z ^ 4 + 8 * c ^ 4 * w ^ 4)) *
            stdNormalPdf w := by
        refine integral_mono_of_nonneg
          (Eventually.of_forall fun w => mul_nonneg (pow_nonneg (le_max_right _ _) 3) (stdNormalPdf_nonneg w)) ?_
          (Eventually.of_forall fun w => ?_)
        · have h0 := integrable_stdNormalPdf.const_mul (8 * |u| ^ 3 + 8 * (1 + 8 * (Real.sqrt v') ^ 4 * z ^ 4))
          have h4 := (integrable_pow_mul_stdNormalPdf 4).const_mul (64 * c ^ 4)
          exact (h0.add h4).congr (Eventually.of_forall fun w => by dsimp only [Pi.add_apply]; ring)
        · apply mul_le_mul_of_nonneg_right _ (stdNormalPdf_nonneg w)
          set t := Real.sqrt v' * z + c * w
          have hmax : 0 ≤ max (u + t) 0 := le_max_right _ _
          have hmle : max (u + t) 0 ≤ |u| + |t| :=
            max_le (add_le_add (le_abs_self u) (le_abs_self t)) (by positivity)
          have hcube : (max (u + t) 0) ^ 3 ≤ (|u| + |t|) ^ 3 := pow_le_pow_left₀ hmax hmle 3
          have h3 : (|u| + |t|) ^ 3 ≤ 8 * |u| ^ 3 + 8 * |t| ^ 3 := by
            have ha : 0 ≤ |u| := abs_nonneg u
            have hb : 0 ≤ |t| := abs_nonneg t
            rcases le_total |u| |t| with h | h
            · have : (|u| + |t|) ^ 3 ≤ (2 * |t|) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
              nlinarith [pow_nonneg ha 3]
            · have : (|u| + |t|) ^ 3 ≤ (2 * |u|) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
              nlinarith [pow_nonneg hb 3]
          have ht3 : |t| ^ 3 ≤ 1 + t ^ 4 := by
            rcases le_or_gt |t| 1 with h1 | h1
            · have : |t| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg t) h1
              linarith [pow_nonneg (sq_nonneg t) 2]
            · have : |t| ^ 3 ≤ |t| ^ 4 := calc
                  |t| ^ 3 = |t| ^ 3 * 1 := (mul_one _).symm
                _ ≤ |t| ^ 3 * |t| := mul_le_mul_of_nonneg_left h1.le (by positivity)
                _ = |t| ^ 4 := by ring
              have h4 : |t| ^ 4 = t ^ 4 := by
                calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
                  _ = (t ^ 2) ^ 2 := by rw [sq_abs]
                  _ = t ^ 4 := by ring
              linarith
          have ht4 : t ^ 4 ≤ 8 * (Real.sqrt v') ^ 4 * z ^ 4 + 8 * c ^ 4 * w ^ 4 := by
            dsimp [t]
            have h1 : (Real.sqrt v' * z + c * w) ^ 2 ≤ 2 * (Real.sqrt v' * z) ^ 2 + 2 * (c * w) ^ 2 := by
              nlinarith [sq_nonneg (Real.sqrt v' * z - c * w)]
            have h2 : (Real.sqrt v' * z + c * w) ^ 4 = ((Real.sqrt v' * z + c * w) ^ 2) ^ 2 := by ring
            have h3' : ((Real.sqrt v' * z) ^ 2 - (c * w) ^ 2) ^ 2 ≥ 0 := sq_nonneg _
            nlinarith [sq_nonneg (Real.sqrt v' * z + c * w)]
          linarith
      refine hbound_w.trans ?_
      have heval : ∫ w : ℝ, (8 * |u| ^ 3 + 8 * (1 + 8 * (Real.sqrt v') ^ 4 * z ^ 4 + 8 * c ^ 4 * w ^ 4)) *
            stdNormalPdf w =
          8 * |u| ^ 3 + 8 * (8 * (Real.sqrt v') ^ 4 * z ^ 4 + 8 * c ^ 4 * (∫ w, w ^ 4 * stdNormalPdf w) + 1) := by
        have hrew : (fun w : ℝ => (8 * |u| ^ 3 + 8 * (1 + 8 * (Real.sqrt v') ^ 4 * z ^ 4 + 8 * c ^ 4 * w ^ 4)) *
              stdNormalPdf w) =
            fun w => (8 * |u| ^ 3 + 8 * (1 + 8 * (Real.sqrt v') ^ 4 * z ^ 4)) * stdNormalPdf w +
                     (64 * c ^ 4) * (w ^ 4 * stdNormalPdf w) := funext fun w => by ring
        rw [hrew, integral_add (integrable_stdNormalPdf.const_mul _)
          ((integrable_pow_mul_stdNormalPdf 4).const_mul _),
          integral_const_mul, integral_const_mul, integral_stdNormalPdf]
        ring
      rw [heval]
    calc (E (fun x => (max ((u + c) + radSum b x) 0) ^ 3) +
          E (fun x => (max ((u - c) + radSum b x) 0) ^ 3)) / 2
        ≤ ((∫ z : ℝ, (max ((u + c) + Real.sqrt v' * z) 0) ^ 3 * stdNormalPdf z) +
           (∫ z : ℝ, (max ((u - c) + Real.sqrt v' * z) 0) ^ 3 * stdNormalPdf z)) / 2 := by linarith
      _ = ∫ z : ℝ, (((max ((u + Real.sqrt v' * z) + c) 0) ^ 3 +
                     (max ((u + Real.sqrt v' * z) - c) 0) ^ 3) / 2) * stdNormalPdf z := hcomb
      _ ≤ ∫ z : ℝ, (∫ w : ℝ, (max (u + (Real.sqrt v' * z + c * w)) 0) ^ 3 * stdNormalPdf w) *
            stdNormalPdf z := by
          refine integral_mono hint_lhs hint_rhs fun z => ?_
          apply mul_le_mul_of_nonneg_right _ (stdNormalPdf_nonneg z)
          have h1c := one_coord_ep3 (u + Real.sqrt v' * z) c
          refine h1c.trans (le_of_eq ?_)
          congr 1; funext w; congr 3; ring
      _ = ∫ z : ℝ, (max (u + Real.sqrt (pow_sum a 2) * z) 0) ^ 3 * stdNormalPdf z := hrot

/-- **One-Sided Cubic Eaton–Pinelis Bound:**
`E[(Y - t)_+³] ≤ E[(√v · Z - t)_+³]`. -/
theorem ep3_one_sided {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (t : ℝ) :
    E (fun x => (max (radSum a x - t) 0) ^ 3) ≤
      ∫ z : ℝ, (max (Real.sqrt (pow_sum a 2) * z - t) 0) ^ 3 * stdNormalPdf z := by
  have h := ep3_shifted a (-t)
  have h1 : (fun x => (max (-t + radSum a x) 0) ^ 3) = fun x => (max (radSum a x - t) 0) ^ 3 :=
    funext fun x => by congr 2; ring
  have h2 : (fun z : ℝ => (max (-t + Real.sqrt (pow_sum a 2) * z) 0) ^ 3 * stdNormalPdf z) =
      fun z => (max (Real.sqrt (pow_sum a 2) * z - t) 0) ^ 3 * stdNormalPdf z :=
    funext fun z => by congr 3; ring
  rwa [h1, h2] at h

/-- **Explicit Gaussian Closed Form** for the one-sided cubic tail (`v > 0`, `u = t / √v`):
`E[(√v · Z - t)_+³] = v √v ((u² + 2) φ(u) - u (u² + 3) Φ(-u))`. -/
theorem ep3_gauss_one_sided_closed_form {v : ℝ} (hv : 0 < v) (t : ℝ) :
    let u := t / Real.sqrt v
    ∫ z : ℝ, (max (Real.sqrt v * z - t) 0) ^ 3 * stdNormalPdf z =
      v * Real.sqrt v * ((u ^ 2 + 2) * stdNormalPdf u - u * (u ^ 2 + 3) * stdNormalTail u) := by
  intro u
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hscale : ∀ z : ℝ, max (Real.sqrt v * z - t) 0 = Real.sqrt v * max (-u + z) 0 := fun z => by
    rw [mul_max_of_nonneg _ _ hsv.le, mul_zero]
    congr 1; dsimp [u]; field_simp [hsv.ne']; ring
  have hrew : (fun z : ℝ => (max (Real.sqrt v * z - t) 0) ^ 3 * stdNormalPdf z) =
      fun z => (Real.sqrt v) ^ 3 * ((max (-u + z) 0) ^ 3 * stdNormalPdf z) := by
    funext z; rw [hscale z, mul_pow]; ring
  rw [hrew, integral_const_mul, gaussExpect_posPart_cube, stdNormalPdf_neg, ← stdNormalTail_eq_cdf_neg]
  have hcube : (Real.sqrt v) ^ 3 = v * Real.sqrt v := by
    calc (Real.sqrt v) ^ 3 = (Real.sqrt v) ^ 2 * Real.sqrt v := by ring
      _ = v * Real.sqrt v := by rw [Real.sq_sqrt hv.le]
  rw [hcube]
  ring

/-! ## 4. Symmetric `(|Y| - t)_+³` Eaton–Pinelis Bound (Section 5.4 & `exact_q9.py`) -/

/-- Exact closed-form symmetric cubic Gaussian tail bound (matching `ep3_rhs_arb` in `exact_q9.py`):
`2 V √V ((u² + 2) φ(u) - u (u² + 3) Φ(-u))` with `u = t / √V`. -/
noncomputable def ep3Rhs (t V : ℝ) : ℝ :=
  if V ≤ 0 then 0
  else
    let u := t / Real.sqrt V
    2 * V * Real.sqrt V * ((u ^ 2 + 2) * stdNormalPdf u - u * (u ^ 2 + 3) * stdNormalTail u)

private lemma max_abs_sub_cube_eq {x t : ℝ} (ht : 0 ≤ t) :
    (max (|x| - t) 0) ^ 3 = (max (x - t) 0) ^ 3 + (max (-x - t) 0) ^ 3 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_right (by linarith : -x - t ≤ 0)]; ring
  · rw [abs_of_nonpos hx, max_eq_right (by linarith : x - t ≤ 0)]; ring

/-- Exact closed form for `E[(|√V · Z| - t)_+³]` (`t ≥ 0`, `V > 0`). -/
theorem ep3_gauss_abs_closed_form {V : ℝ} (hV : 0 < V) {t : ℝ} (ht : 0 ≤ t) :
    let u := t / Real.sqrt V
    ∫ z : ℝ, (max (|Real.sqrt V * z| - t) 0) ^ 3 * stdNormalPdf z =
      2 * V * Real.sqrt V * ((u ^ 2 + 2) * stdNormalPdf u - u * (u ^ 2 + 3) * stdNormalTail u) := by
  intro u
  have hsplit : (fun z : ℝ => (max (|Real.sqrt V * z| - t) 0) ^ 3 * stdNormalPdf z) =
      fun z => (max (Real.sqrt V * z - t) 0) ^ 3 * stdNormalPdf z +
               (max (-(Real.sqrt V * z) - t) 0) ^ 3 * stdNormalPdf z := by
    funext z; rw [max_abs_sub_cube_eq ht]; ring
  have hint1 : Integrable (fun z : ℝ => (max (Real.sqrt V * z - t) 0) ^ 3 * stdNormalPdf z) := by
    have h := integrable_max_cube_mul_stdNormalPdf (-t) (Real.sqrt V)
    exact h.congr (Eventually.of_forall fun z => by
      have ha : -t + Real.sqrt V * z = Real.sqrt V * z - t := by ring
      dsimp only; rw [ha])
  have hint2 : Integrable (fun z : ℝ => (max (-(Real.sqrt V * z) - t) 0) ^ 3 * stdNormalPdf z) := by
    have h := integrable_max_cube_mul_stdNormalPdf (-t) (-Real.sqrt V)
    exact h.congr (Eventually.of_forall fun z => by
      have ha : -t + -Real.sqrt V * z = -(Real.sqrt V * z) - t := by ring
      dsimp only; rw [ha])
  have hsym : ∫ z : ℝ, (max (-(Real.sqrt V * z) - t) 0) ^ 3 * stdNormalPdf z =
      ∫ z : ℝ, (max (Real.sqrt V * z - t) 0) ^ 3 * stdNormalPdf z := by
    have hneg := integral_neg_eq_self
      (fun z : ℝ => (max (Real.sqrt V * z - t) 0) ^ 3 * stdNormalPdf z) volume
    rw [← hneg]
    congr 1; funext z; rw [stdNormalPdf_neg]; congr 3; ring
  rw [hsplit, integral_add hint1 hint2, hsym, ep3_gauss_one_sided_closed_form hV t]
  dsimp [u]; ring

/-- **Symmetric Cubic Eaton–Pinelis Bound (`t ≥ 0`):**
`E[(|Y| - t)_+³] ≤ E[(|√v · Z| - t)_+³]`. -/
theorem ep3_abs {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    E (fun x => (max (|radSum a x| - t) 0) ^ 3) ≤
      ∫ z : ℝ, (max (|Real.sqrt (pow_sum a 2) * z| - t) 0) ^ 3 * stdNormalPdf z := by
  have hsplit : (fun x : ι → Bool => (max (|radSum a x| - t) 0) ^ 3) =
      fun x => (max (radSum a x - t) 0) ^ 3 + (max (radSum (fun i => -a i) x - t) 0) ^ 3 := by
    funext x
    have hrad : radSum (fun i => -a i) x = -radSum a x := by
      unfold radSum; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hrad, max_abs_sub_cube_eq ht]
  have hpow : pow_sum (fun i => -a i) 2 = pow_sum a 2 := by
    unfold pow_sum; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit, E_add]
  have h1 := ep3_one_sided a t
  have h2 := ep3_one_sided (fun i => -a i) t
  rw [hpow] at h2
  have hsym : ∫ z : ℝ, (max (-(Real.sqrt (pow_sum a 2) * z) - t) 0) ^ 3 * stdNormalPdf z =
      ∫ z : ℝ, (max (Real.sqrt (pow_sum a 2) * z - t) 0) ^ 3 * stdNormalPdf z := by
    have hneg := integral_neg_eq_self
      (fun z : ℝ => (max (Real.sqrt (pow_sum a 2) * z - t) 0) ^ 3 * stdNormalPdf z) volume
    rw [← hneg]
    congr 1; funext z; rw [stdNormalPdf_neg]; congr 3; ring
  have hint1 : Integrable (fun z : ℝ => (max (Real.sqrt (pow_sum a 2) * z - t) 0) ^ 3 * stdNormalPdf z) := by
    have h := integrable_max_cube_mul_stdNormalPdf (-t) (Real.sqrt (pow_sum a 2))
    exact h.congr (Eventually.of_forall fun z => by
      have ha : -t + Real.sqrt (pow_sum a 2) * z = Real.sqrt (pow_sum a 2) * z - t := by ring
      dsimp only; rw [ha])
  have hint2 : Integrable (fun z : ℝ => (max (-(Real.sqrt (pow_sum a 2) * z) - t) 0) ^ 3 * stdNormalPdf z) := by
    have h := integrable_max_cube_mul_stdNormalPdf (-t) (-Real.sqrt (pow_sum a 2))
    exact h.congr (Eventually.of_forall fun z => by
      have ha : -t + -Real.sqrt (pow_sum a 2) * z = -(Real.sqrt (pow_sum a 2) * z) - t := by ring
      dsimp only; rw [ha])
  have hrhs_split : ∫ z : ℝ, (max (|Real.sqrt (pow_sum a 2) * z| - t) 0) ^ 3 * stdNormalPdf z =
      (∫ z : ℝ, (max (Real.sqrt (pow_sum a 2) * z - t) 0) ^ 3 * stdNormalPdf z) +
      (∫ z : ℝ, (max (-(Real.sqrt (pow_sum a 2) * z) - t) 0) ^ 3 * stdNormalPdf z) := by
    rw [← integral_add hint1 hint2]
    congr 1; funext z; rw [max_abs_sub_cube_eq ht]; ring
  rw [hrhs_split, hsym]
  linarith

/-- **Box-Uniform Cubic Eaton–Pinelis Bound (Section 5.4 & `ep3_rhs_arb` in `exact_q9.py`):**
For any `t ≥ 0` and `v = ∑ a_i² ≤ V_hi`:
`E[(|Y| - t)_+³] ≤ ep3Rhs t V_hi`,
where for `V_hi > 0`, `ep3Rhs t V_hi = 2 V_hi √V_hi ((u² + 2) φ(u) - u (u² + 3) Φ(-u))`
(`u = t / √V_hi`), and for `V_hi = 0`, `ep3Rhs t 0 = 0`. -/
theorem ep3_abs_box {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    {t V_hi : ℝ} (ht : 0 ≤ t) (hv_le : pow_sum a 2 ≤ V_hi) :
    E (fun x => (max (|radSum a x| - t) 0) ^ 3) ≤ ep3Rhs t V_hi := by
  have hv_nn : 0 ≤ pow_sum a 2 := pow_sum_two_nonneg a
  have hV_nn : 0 ≤ V_hi := hv_nn.trans hv_le
  rcases eq_or_lt_of_le hV_nn with rfl | hV_pos
  · -- `V_hi = 0` ⇒ `pow_sum a 2 = 0` ⇒ `a_i = 0` ⇒ `radSum a = 0`.
    have hv0 : pow_sum a 2 = 0 := le_antisymm hv_le hv_nn
    have ha0 : ∀ i : ι, a i = 0 := fun i => by
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (a j))).mp hv0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hsq
    have hrad0 : ∀ x, radSum a x = 0 := fun x => by
      unfold radSum; exact Finset.sum_eq_zero fun i _ => by rw [ha0 i, zero_mul]
    have hzero : (fun x => (max (|radSum a x| - t) 0) ^ 3) = fun _ => (0 : ℝ) := by
      funext x; rw [hrad0 x, abs_zero, max_eq_right (by linarith)]; norm_num
    rw [hzero, E_const]; unfold ep3Rhs; simp
  · -- `V_hi > 0`: monotonicity in variance `v ≤ V_hi` + closed form.
    have hint : ∀ V : ℝ, Integrable (fun z : ℝ => (max (|Real.sqrt V * z| - t) 0) ^ 3 * stdNormalPdf z) := by
      intro V
      have h1 := integrable_max_cube_mul_stdNormalPdf (-t) (Real.sqrt V)
      have h2 := integrable_max_cube_mul_stdNormalPdf (-t) (-Real.sqrt V)
      exact (h1.add h2).congr (Eventually.of_forall fun z => by
        dsimp only [Pi.add_apply]
        rw [max_abs_sub_cube_eq ht]
        have ha1 : -t + Real.sqrt V * z = Real.sqrt V * z - t := by ring
        have ha2 : -t + -Real.sqrt V * z = -(Real.sqrt V * z) - t := by ring
        rw [ha1, ha2]; ring)
    have hmono : ∫ z : ℝ, (max (|Real.sqrt (pow_sum a 2) * z| - t) 0) ^ 3 * stdNormalPdf z ≤
        ∫ z : ℝ, (max (|Real.sqrt V_hi * z| - t) 0) ^ 3 * stdNormalPdf z := by
      refine integral_mono (hint (pow_sum a 2)) (hint V_hi) fun z => ?_
      apply mul_le_mul_of_nonneg_right _ (stdNormalPdf_nonneg z)
      have hsq_le : Real.sqrt (pow_sum a 2) ≤ Real.sqrt V_hi := Real.sqrt_le_sqrt hv_le
      have habs_le : |Real.sqrt (pow_sum a 2) * z| ≤ |Real.sqrt V_hi * z| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_right hsq_le (abs_nonneg z)
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 (by linarith)) 3
    calc E (fun x => (max (|radSum a x| - t) 0) ^ 3)
        ≤ ∫ z : ℝ, (max (|Real.sqrt (pow_sum a 2) * z| - t) 0) ^ 3 * stdNormalPdf z := ep3_abs a ht
      _ ≤ ∫ z : ℝ, (max (|Real.sqrt V_hi * z| - t) 0) ^ 3 * stdNormalPdf z := hmono
      _ = ep3Rhs t V_hi := by
          unfold ep3Rhs
          rw [if_neg (not_le.mpr hV_pos)]
          exact ep3_gauss_abs_closed_form hV_pos ht

end YuQ9.Tails
/-! upstream: YuQ9.Tails.LowBetaAux -/
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Tails.LowBetaAux`: Analytic Auxiliary Lemmas for `exp_y` and `erf_lin` (Section 5.6)

Modular analytic building blocks for `YuQ9.Tails.LowBeta` (Proposition 5.6 of
`refs/yu_q9_end_to_end_proof.tex`):

1. **Log-cosine fourth-order bound** (`neg_log_cos_sub_half_sq_le`): for `0 < u₀ < π/2`,
   `c₀ = (-log(cos u₀) - u₀²/2) / u₀⁴ > 0`, and `|u| ≤ u₀`:
   `-log(cos u) - u²/2 ≤ c₀ u⁴`, proved via elementary calculus (`r'''(x) = x sin x ≥ 0`).
2. **Unimodality** (`unimodal_v_div_pow52`): `v ↦ v / ((1 + 2 g v)² √(1 + 2 g v))` peaks at
   `1 / (3 g)`.
3. **Finite-cube `L²` Minkowski integral inequality** (`sqrt_E_integral_sq_le`).
4. **Frullani's Gaussian integral** (`frullani_gaussian`) and high-frequency exponential tail
   (`integral_Ioi_exp_neg_div_w_le`).
5. **Complex noise-operator product norm bound** (`E_T_sin_sub_sq_le`) for
   `‖T_r[sin(w Y)] - e^{-ω v w² / 2} sin(r w Y)‖₂²`.
6. **Finite Taylor bounds for `cos` up to degree 8** and the exact **one-sided `u⁶` remainder
   bounds** `R_A(u) ≤ K_A u⁶` and `-R_B(u) ≤ K_B u⁶` (`remainder_A_le`, `neg_remainder_B_le`)
   matching `closed_form_u6_consts_arb` in `exact_q9.py`.
-/

namespace YuQ9.Tails

open MeasureTheory Set Filter Finset QStab QStab.HC
open scoped Topology

/-! ## 1. Log-Cosine Fourth-Order Bound and Unimodality (for `exp_y`) -/

/-- Elementary monotonicity: `u ↦ (-log(cos u) - u²/2) / u⁴` is nondecreasing on `(0, π/2)` and
positive, hence `-log(cos u) - u²/2 ≤ c₀ u⁴` on `[-u₀, u₀]` for any `0 < u₀ < π/2`. -/
theorem neg_log_cos_sub_half_sq_le {u₀ : ℝ} (hu₀_pos : 0 < u₀) (hu₀_lt : u₀ < Real.pi / 2) :
    let c₀ := (-Real.log (Real.cos u₀) - u₀ ^ 2 / 2) / u₀ ^ 4
    0 < c₀ ∧ ∀ u : ℝ, |u| ≤ u₀ → -Real.log (Real.cos u) - u ^ 2 / 2 ≤ c₀ * u ^ 4 := by
  intro c₀
  -- Step A: `r(x) = x (2 + cos x) - 3 sin x ≥ 0` on `[0, π]`.
  let r : ℝ → ℝ := fun x => x * (2 + Real.cos x) - 3 * Real.sin x
  let r' : ℝ → ℝ := fun x => 2 - 2 * Real.cos x - x * Real.sin x
  let r'' : ℝ → ℝ := fun x => Real.sin x - x * Real.cos x
  have hr_deriv : ∀ x, HasDerivAt r (r' x) x := fun x => by
    dsimp [r, r']
    have h1 := (hasDerivAt_id x).mul ((hasDerivAt_const x (2 : ℝ)).add (Real.hasDerivAt_cos x))
    have h2 := (Real.hasDerivAt_sin x).const_mul 3
    exact (h1.sub h2).congr_deriv (by dsimp only [Pi.add_apply, id_eq]; ring)
  have hr'_deriv : ∀ x, HasDerivAt r' (r'' x) x := fun x => by
    dsimp [r', r'']
    have h1 := (hasDerivAt_const x (2 : ℝ)).sub ((Real.hasDerivAt_cos x).const_mul 2)
    have h2 := (hasDerivAt_id x).mul (Real.hasDerivAt_sin x)
    exact (h1.sub h2).congr_deriv (by dsimp only [id_eq]; ring)
  have hr''_deriv : ∀ x, HasDerivAt r'' (x * Real.sin x) x := fun x => by
    dsimp [r'']
    have h1 := Real.hasDerivAt_sin x
    have h2 := (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
    exact (h1.sub h2).congr_deriv (by dsimp only [id_eq]; ring)
  have hr''_nn : ∀ x ∈ Icc (0 : ℝ) Real.pi, 0 ≤ r'' x := by
    have hmono : MonotoneOn r'' (Icc (0 : ℝ) Real.pi) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
        (continuous_iff_continuousAt.mpr fun x => (hr''_deriv x).continuousAt).continuousOn
        (fun x _ => (hr''_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx; rw [(hr''_deriv x).deriv]
          exact mul_nonneg hx.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le))
    intro x hx
    have h0 : r'' 0 = 0 := by simp [r'']
    rw [← h0]; exact hmono ⟨le_rfl, Real.pi_pos.le⟩ hx hx.1
  have hr'_nn : ∀ x ∈ Icc (0 : ℝ) Real.pi, 0 ≤ r' x := by
    have hmono : MonotoneOn r' (Icc (0 : ℝ) Real.pi) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
        (continuous_iff_continuousAt.mpr fun x => (hr'_deriv x).continuousAt).continuousOn
        (fun x _ => (hr'_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx; rw [(hr'_deriv x).deriv]
          exact hr''_nn x ⟨hx.1.le, hx.2.le⟩)
    intro x hx
    have h0 : r' 0 = 0 := by simp [r']
    rw [← h0]; exact hmono ⟨le_rfl, Real.pi_pos.le⟩ hx hx.1
  have hr_nn : ∀ x ∈ Icc (0 : ℝ) Real.pi, 0 ≤ r x := by
    have hmono : MonotoneOn r (Icc (0 : ℝ) Real.pi) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
        (continuous_iff_continuousAt.mpr fun x => (hr_deriv x).continuousAt).continuousOn
        (fun x _ => (hr_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx; rw [(hr_deriv x).deriv]
          exact hr'_nn x ⟨hx.1.le, hx.2.le⟩)
    intro x hx
    have h0 : r 0 = 0 := by simp [r]
    rw [← h0]; exact hmono ⟨le_rfl, Real.pi_pos.le⟩ hx hx.1
  -- Step B: `q(u) = u * (sin u / cos u) + 4 * log(cos u) + u² ≥ 0` on `[0, u₀]`.
  let q : ℝ → ℝ := fun u => u * (Real.sin u / Real.cos u) + 4 * Real.log (Real.cos u) + u ^ 2
  have hcos_pos : ∀ u ∈ Icc (0 : ℝ) u₀, 0 < Real.cos u := fun u hu =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], lt_of_le_of_lt hu.2 hu₀_lt⟩
  have hq_deriv : ∀ u ∈ Icc (0 : ℝ) u₀, HasDerivAt q (r (2 * u) / (2 * Real.cos u ^ 2)) u := by
    intro u hu
    have hcpos : 0 < Real.cos u := hcos_pos u hu
    have hcne : Real.cos u ≠ 0 := hcpos.ne'
    have htan : HasDerivAt (fun t : ℝ => Real.sin t / Real.cos t) (1 / Real.cos u ^ 2) u := by
      have h := (Real.hasDerivAt_sin u).div (Real.hasDerivAt_cos u) hcne
      refine h.congr_deriv ?_
      have hsc := Real.sin_sq_add_cos_sq u
      field_simp [hcne]; nlinarith
    have h1 := (hasDerivAt_id u).mul htan
    have h2 := ((Real.hasDerivAt_cos u).log hcne).const_mul 4
    have h3 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    refine ((h1.add h2).add h3).congr_deriv ?_
    dsimp [r]
    rw [Real.cos_two_mul, Real.sin_two_mul]
    field_simp [hcne]; ring
  have hq_nn : ∀ u ∈ Icc (0 : ℝ) u₀, 0 ≤ q u := by
    have hmono : MonotoneOn q (Icc (0 : ℝ) u₀) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 u₀)
        (fun u hu => (hq_deriv u hu).continuousAt.continuousWithinAt)
        (fun u hu => by
          rw [interior_Icc] at hu
          exact (hq_deriv u ⟨hu.1.le, hu.2.le⟩).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [interior_Icc] at hu
          rw [(hq_deriv u ⟨hu.1.le, hu.2.le⟩).deriv]
          exact div_nonneg (hr_nn (2 * u) ⟨by linarith [hu.1], by linarith [hu.2, hu₀_lt]⟩) (by positivity))
    intro u hu
    have h0 : q 0 = 0 := by simp [q]
    rw [← h0]; exact hmono ⟨le_rfl, hu₀_pos.le⟩ hu hu.1
  -- Step C: `g(u) = (-log(cos u) - u²/2) / u⁴` is nondecreasing on `(0, u₀]`.
  let f : ℝ → ℝ := fun u => -Real.log (Real.cos u) - u ^ 2 / 2
  have hf_deriv : ∀ u ∈ Icc (0 : ℝ) u₀, HasDerivAt f (Real.sin u / Real.cos u - u) u := by
    intro u hu
    have hcne : Real.cos u ≠ 0 := (hcos_pos u hu).ne'
    have h1 := ((Real.hasDerivAt_cos u).log hcne).neg
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) u u :=
      ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by simp)
    exact (h1.sub h2).congr_deriv (by ring)
  -- Also `f(u₀) > 0` (since `f'(u) = (sin u - u cos u) / cos u = r''(u) / cos u > 0` on `(0, u₀]`).
  have hf_pos : 0 < f u₀ := by
    have h0 : f 0 = 0 := by simp [f]
    -- Use MVT on `[0, u₀]`: `f(u₀) - f(0) = f'(ξ) * u₀` with `ξ ∈ (0, u₀)`.
    have hmvt := exists_hasDerivAt_eq_slope f (fun u => Real.sin u / Real.cos u - u) hu₀_pos
      (fun u hu => (hf_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu => hf_deriv u ⟨hu.1.le, hu.2.le⟩)
    obtain ⟨ξ, hξ, hslope⟩ := hmvt
    have hξ_pos : 0 < ξ := hξ.1
    have hξ_lt : ξ < Real.pi / 2 := hξ.2.trans hu₀_lt
    -- `r''(ξ) > 0` since `r'''(x) = x sin x > 0` on `(0, ξ]`.
    have hr''_pos : 0 < r'' ξ := by
      have hm2 := exists_hasDerivAt_eq_slope r'' (fun x => x * Real.sin x) hξ_pos
        (continuous_iff_continuousAt.mpr fun x => (hr''_deriv x).continuousAt).continuousOn
        (fun x _ => hr''_deriv x)
      obtain ⟨η, hη, hη_eq⟩ := hm2
      have h0' : r'' 0 = 0 := by simp [r'']
      rw [h0', sub_zero, sub_zero] at hη_eq
      have hsin_pos : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη.1 (by linarith [hη.2, hξ_lt, Real.pi_pos])
      have hprod_pos : 0 < η * Real.sin η := mul_pos hη.1 hsin_pos
      have hr_eq : r'' ξ = η * Real.sin η * ξ := ((eq_div_iff hξ_pos.ne').mp hη_eq).symm
      rw [hr_eq]; exact mul_pos hprod_pos hξ_pos
    have hderiv_pos : 0 < Real.sin ξ / Real.cos ξ - ξ := by
      have hcpos := hcos_pos ξ ⟨hξ.1.le, hξ.2.le⟩
      have heq : Real.sin ξ / Real.cos ξ - ξ = r'' ξ / Real.cos ξ := by
        dsimp [r'']; field_simp [hcpos.ne']
      rw [heq]; exact div_pos hr''_pos hcpos
    rw [h0, sub_zero, sub_zero] at hslope
    have hf_eq : f u₀ = (Real.sin ξ / Real.cos ξ - ξ) * u₀ := ((eq_div_iff hu₀_pos.ne').mp hslope).symm
    rw [hf_eq]; exact mul_pos hderiv_pos hu₀_pos
  have hc₀_pos : 0 < c₀ := div_pos hf_pos (pow_pos hu₀_pos 4)
  refine ⟨hc₀_pos, ?_⟩
  intro u hu
  suffices hnn : ∀ t : ℝ, 0 ≤ t → t ≤ u₀ → f t ≤ c₀ * t ^ 4 by
    rcases le_total 0 u with h | h
    · exact hnn u h (by rwa [abs_of_nonneg h] at hu)
    · have h1 := hnn (-u) (by linarith) (by rwa [abs_of_nonpos h] at hu)
      dsimp [f] at h1 ⊢
      rw [Real.cos_neg, neg_sq] at h1
      have h4 : (-u) ^ 4 = u ^ 4 := by ring
      rwa [h4] at h1
  intro t ht0 htu₀
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [f]
  · -- Show `g(x) = f(x) / x^4` is monotone on `[t, u₀]`.
    let g : ℝ → ℝ := fun x => f x / x ^ 4
    have hg_deriv : ∀ x ∈ Icc t u₀, HasDerivAt g (q x / x ^ 5) x := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le ht_pos hx.1
      have hx4 : x ^ 4 ≠ 0 := pow_ne_zero 4 hx_pos.ne'
      have hpow : HasDerivAt (fun z : ℝ => z ^ 4) (4 * x ^ 3) x := by
        simpa using hasDerivAt_pow 4 x
      have hdiv := (hf_deriv x ⟨hx_pos.le, hx.2⟩).div hpow hx4
      refine hdiv.congr_deriv ?_
      dsimp [q, f]
      field_simp [hx_pos.ne']; ring
    have hg_mono : MonotoneOn g (Icc t u₀) :=
      monotoneOn_of_deriv_nonneg (convex_Icc t u₀)
        (fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          exact (hg_deriv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          rw [(hg_deriv x ⟨hx.1.le, hx.2.le⟩).deriv]
          have hx_pos : 0 < x := lt_of_lt_of_le ht_pos hx.1.le
          exact div_nonneg (hq_nn x ⟨hx_pos.le, hx.2.le⟩) (pow_nonneg hx_pos.le 5))
    have hgle : g t ≤ g u₀ := hg_mono ⟨le_rfl, htu₀⟩ ⟨htu₀, le_rfl⟩ htu₀
    have hgu0 : g u₀ = c₀ := rfl
    rw [hgu0] at hgle
    exact (div_le_iff₀ (pow_pos ht_pos 4)).mp hgle

/-- Unimodality of `h(v) = v / ((1 + 2 g v)² √(1 + 2 g v))` on `[0, ∞)` (peaks at `v = 1 / (3 g)`). -/
theorem unimodal_v_div_pow52 {g V_lo V_hi v : ℝ}
    (hg : 0 < g) (hVlo : 0 ≤ V_lo) (hvlo : V_lo ≤ v) (hvhi : v ≤ V_hi) :
    let h : ℝ → ℝ := fun x => x / ((1 + 2 * g * x) ^ 2 * Real.sqrt (1 + 2 * g * x))
    let v_pk : ℝ := min V_hi (max V_lo (1 / (3 * g)))
    h v ≤ h v_pk := by
  intro h v_pk
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt h ((1 - 3 * g * x) / ((1 + 2 * g * x) ^ 3 * Real.sqrt (1 + 2 * g * x))) x := by
    intro x hx
    have hpos : 0 < 1 + 2 * g * x := by nlinarith [hx.out]
    have hsq_pos : 0 < Real.sqrt (1 + 2 * g * x) := Real.sqrt_pos.mpr hpos
    have hlin : HasDerivAt (fun t : ℝ => 1 + 2 * g * t) (2 * g) x :=
      ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul (2 * g))).congr_deriv (by ring)
    have hsq2 : HasDerivAt (fun t : ℝ => (1 + 2 * g * t) ^ 2) (2 * (1 + 2 * g * x) * (2 * g)) x := by
      have h1 := (hasDerivAt_pow 2 (1 + 2 * g * x)).comp x hlin
      exact h1.congr_deriv (by norm_num)
    have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 + 2 * g * t))
        (2 * g / (2 * Real.sqrt (1 + 2 * g * x))) x := by
      have h1 := (Real.hasDerivAt_sqrt hpos.ne').comp x hlin
      exact h1.congr_deriv (by ring)
    have hden := hsq2.mul hsqrt
    have hden_ne : (1 + 2 * g * x) ^ 2 * Real.sqrt (1 + 2 * g * x) ≠ 0 := by positivity
    have hq := (hasDerivAt_id x).div hden hden_ne
    refine hq.congr_deriv ?_
    dsimp only [Pi.mul_apply, id_eq]
    have hsq_id : Real.sqrt (1 + 2 * g * x) ^ 2 = 1 + 2 * g * x := Real.sq_sqrt hpos.le
    field_simp [hpos.ne', hsq_pos.ne']
    nlinarith [hsq_id]
  have hmono : MonotoneOn h (Icc (0 : ℝ) (1 / (3 * g))) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / (3 * g)))
      (fun x hx => (hderiv x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (hderiv x hx.1.le).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(hderiv x hx.1.le).deriv]
        have hpos : 0 < 1 + 2 * g * x := by nlinarith [hx.1]
        have hnum : 0 ≤ 1 - 3 * g * x := by
          have := (le_div_iff₀ (by positivity : 0 < 3 * g)).mp hx.2.le; linarith
        exact div_nonneg hnum (by positivity))
  have hpeak_pos : (0 : ℝ) ≤ 1 / (3 * g) := by positivity
  have hanti : AntitoneOn h (Ici (1 / (3 * g))) :=
    antitoneOn_of_deriv_nonpos (convex_Ici (1 / (3 * g)))
      (fun x hx => (hderiv x (hpeak_pos.trans hx)).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        exact (hderiv x (hpeak_pos.trans hx.le)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        rw [(hderiv x (hpeak_pos.trans hx.le)).deriv]
        have hx0 : 0 ≤ x := hpeak_pos.trans hx.le
        have hpos : 0 < 1 + 2 * g * x := by nlinarith
        have hnum : 1 - 3 * g * x ≤ 0 := by
          have := (div_le_iff₀ (by positivity : 0 < 3 * g)).mp hx.le; linarith
        exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity))
  have hv0 : 0 ≤ v := hVlo.trans hvlo
  rcases le_total v (1 / (3 * g)) with hle | hge
  · -- `v ≤ 1/(3g)`: `v ≤ v_pk ≤ 1/(3g)`.
    have hv_le_pk : v ≤ v_pk := by
      dsimp [v_pk]; exact le_min hvhi (le_max_of_le_right hle)
    have hpk_le : v_pk ≤ 1 / (3 * g) := by
      dsimp [v_pk]
      have : max V_lo (1 / (3 * g)) = 1 / (3 * g) := max_eq_right (hvlo.trans hle)
      rw [this]; exact min_le_right _ _
    exact hmono ⟨hv0, hle⟩ ⟨hv0.trans hv_le_pk, hpk_le⟩ hv_le_pk
  · -- `1/(3g) ≤ v`: `1/(3g) ≤ v_pk ≤ v`.
    have hpk_le_v : v_pk ≤ v := by
      dsimp [v_pk]
      have h1 : max V_lo (1 / (3 * g)) ≤ v := max_le hvlo hge
      exact (min_le_right _ _).trans h1
    have hpeak_le_pk : 1 / (3 * g) ≤ v_pk := by
      dsimp [v_pk]; exact le_min (hge.trans hvhi) (le_max_right _ _)
    exact hanti hpeak_le_pk hge hpk_le_v

/-! ## 2. Finite-Cube `L²` Minkowski Integral Inequality -/

/-- **Finite-cube `L²` Minkowski integral inequality:**
`√(E[(∫_{w ∈ S} F(w, ·))²]) ≤ ∫_{w ∈ S} √(E[F(w, ·)²])`. -/
theorem sqrt_E_integral_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set ℝ} {F : ℝ → (ι → Bool) → ℝ}
    (hF_int : ∀ x, IntegrableOn (fun w => F w x) S volume)
    (hN_int : IntegrableOn (fun w => Real.sqrt (E (fun x => F w x ^ 2))) S volume) :
    Real.sqrt (E (fun x => (∫ w in S, F w x) ^ 2)) ≤
      ∫ w in S, Real.sqrt (E (fun x => F w x ^ 2)) := by
  set h : (ι → Bool) → ℝ := fun x => ∫ w in S, F w x
  set N : ℝ := Real.sqrt (E (fun x => h x ^ 2))
  have hEh_nn : 0 ≤ E (fun x => h x ^ 2) := E_nonneg_of fun x => sq_nonneg _
  have hN_nn : 0 ≤ N := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hN_nn with hN0 | hN_pos
  · rw [← hN0]
    exact setIntegral_nonneg_of_ae (Eventually.of_forall fun w => Real.sqrt_nonneg _)
  · -- `N² = E[h²] = ∫_{w ∈ S} E[h · F(w)] ≤ ∫_{w ∈ S} N · √(E[F(w)²]) = N · ∫_{w ∈ S} √(E[F(w)²])`.
    have hN2 : N ^ 2 = ∫ w in S, E (fun x => h x * F w x) := by
      rw [Real.sq_sqrt hEh_nn]
      have h1 : ∀ x : ι → Bool, h x ^ 2 = ∫ w in S, h x * F w x := fun x => by
        rw [sq, integral_const_mul]
      simp_rw [h1]
      unfold E
      rw [← integral_finsetSum _ fun x _ => (hF_int x).const_mul (h x), ← integral_div]
    have hE_int : IntegrableOn (fun w => E (fun x => h x * F w x)) S volume := by
      unfold E
      exact (integrable_finsetSum Finset.univ fun x _ => (hF_int x).const_mul (h x)).div_const _
    have hle : ∫ w in S, E (fun x => h x * F w x) ≤
        ∫ w in S, N * Real.sqrt (E (fun x => F w x ^ 2)) := by
      refine integral_mono hE_int (hN_int.const_mul N) fun w => ?_
      have hcs := E_mul_sq_le h (F w)
      have hFw_nn : 0 ≤ E (fun x => F w x ^ 2) := E_nonneg_of fun x => sq_nonneg _
      have hsq : E (fun x => h x * F w x) ^ 2 ≤ (N * Real.sqrt (E (fun x => F w x ^ 2))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hEh_nn, Real.sq_sqrt hFw_nn]; exact hcs
      have hrhs_nn : 0 ≤ N * Real.sqrt (E (fun x => F w x ^ 2)) := mul_nonneg hN_nn (Real.sqrt_nonneg _)
      nlinarith
    rw [integral_const_mul] at hle
    rw [← hN2] at hle
    nlinarith

/-! ## 3. Frullani's Gaussian Integral and High-Frequency Tail -/

/-- Exact exponential integral `∫_{w > Ω} w exp(-A w²) dw = exp(-A Ω²) / (2 A)` for `A > 0`. -/
lemma setIntegral_Ioi_mul_exp_neg_sq {A : ℝ} (hA : 0 < A) (Ω : ℝ) :
    ∫ w in Ioi Ω, w * Real.exp (-A * w ^ 2) = Real.exp (-A * Ω ^ 2) / (2 * A) := by
  let F : ℝ → ℝ := fun w => -Real.exp (-A * w ^ 2) / (2 * A)
  have hF' : ∀ w ∈ Ici Ω, HasDerivAt F (w * Real.exp (-A * w ^ 2)) w := fun w _ => by
    dsimp [F]
    have hsq : HasDerivAt (fun t : ℝ => -A * t ^ 2) (-2 * A * w) w :=
      ((hasDerivAt_pow 2 w).const_mul (-A)).congr_deriv (by simp; ring)
    have hexp := (Real.hasDerivAt_exp (-A * w ^ 2)).comp w hsq
    refine (hexp.neg.div_const (2 * A)).congr_deriv ?_
    field_simp [hA.ne']
  have hF_top : Tendsto F atTop (𝓝 0) := by
    have h0 := (tendsto_pow_mul_exp_neg_mul_sq_atTop 0 hA).const_mul (-(1 / (2 * A)))
    simp only [mul_zero] at h0
    refine h0.congr fun w => ?_
    dsimp [F]; rw [pow_zero, one_mul]; ring
  have hint : IntegrableOn (fun w : ℝ => w * Real.exp (-A * w ^ 2)) (Ioi Ω) volume :=
    ((integrable_pow_mul_exp_neg_mul_sq 1 hA).congr (Eventually.of_forall fun w => by
      dsimp only; rw [pow_one])).integrableOn
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hF' hint hF_top
  rw [h]; dsimp [F]; ring

/-- High-frequency tail bound: for `A > 0` and `Ω > 0`,
`∫_{w > Ω} (exp(-A w²) / w) dw ≤ exp(-A Ω²) / (2 A Ω²)`. -/
theorem integral_Ioi_exp_neg_div_w_le {A Ω : ℝ} (hA : 0 < A) (hΩ : 0 < Ω) :
    ∫ w in Ioi Ω, Real.exp (-A * w ^ 2) / w ≤ Real.exp (-A * Ω ^ 2) / (2 * A * Ω ^ 2) := by
  have hint_lhs : IntegrableOn (fun w : ℝ => Real.exp (-A * w ^ 2) / w) (Ioi Ω) volume := by
    refine ((integrable_exp_neg_mul_sq hA).const_mul (1 / Ω)).integrableOn.mono'
      (ContinuousOn.aestronglyMeasurable (by
        intro w hw; exact ((Continuous.continuousAt (by fun_prop)).div continuousAt_id
          (ne_of_gt (lt_trans hΩ hw))).continuousWithinAt) measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w hw => ?_))
    have hw_pos : 0 < w := lt_trans hΩ hw
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hw_pos), one_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hΩ hw.out.le) (Real.exp_pos _).le
  have hint_rhs : IntegrableOn (fun w : ℝ => (1 / Ω ^ 2) * (w * Real.exp (-A * w ^ 2))) (Ioi Ω) volume :=
    (((integrable_pow_mul_exp_neg_mul_sq 1 hA).congr (Eventually.of_forall fun w => by
      dsimp only; rw [pow_one])).const_mul (1 / Ω ^ 2)).integrableOn
  calc ∫ w in Ioi Ω, Real.exp (-A * w ^ 2) / w
      ≤ ∫ w in Ioi Ω, (1 / Ω ^ 2) * (w * Real.exp (-A * w ^ 2)) := by
        refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun w hw => ?_
        have hw_pos : 0 < w := lt_trans hΩ hw
        have hinv : 1 / w ≤ w / Ω ^ 2 := by
          rw [div_le_div_iff₀ hw_pos (sq_pos_of_pos hΩ)]
          nlinarith [hw.out]
        have hmul := mul_le_mul_of_nonneg_right hinv (Real.exp_pos (-A * w ^ 2)).le
        linarith [show (1 / w) * Real.exp (-A * w ^ 2) = Real.exp (-A * w ^ 2) / w by ring,
          show (w / Ω ^ 2) * Real.exp (-A * w ^ 2) = (1 / Ω ^ 2) * (w * Real.exp (-A * w ^ 2)) by ring]
    _ = (1 / Ω ^ 2) * ∫ w in Ioi Ω, w * Real.exp (-A * w ^ 2) := integral_const_mul _ _
    _ = (1 / Ω ^ 2) * (Real.exp (-A * Ω ^ 2) / (2 * A)) := by rw [setIntegral_Ioi_mul_exp_neg_sq hA Ω]
    _ = Real.exp (-A * Ω ^ 2) / (2 * A * Ω ^ 2) := by ring

/-- Integrability of `(exp(-p w²) - exp(-q w²)) / w` on `(0, ∞)` for `p, q > 0`. -/
lemma integrableOn_frullani_gaussian {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun w : ℝ => (Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)) / w) (Ioi (0 : ℝ)) volume := by
  have hsplit : Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, integrableOn_union]
  constructor
  · -- On `(0, 1]`, bounded by `|p - q|`.
    have hcont : ContinuousOn (fun w : ℝ => (Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)) / w) (Ioc 0 1) := by
      intro w hw
      exact (((Continuous.continuousAt (by fun_prop)).div continuousAt_id (ne_of_gt hw.1))).continuousWithinAt
    refine (integrableOn_const (C := |p - q|) (hs := measure_Ioc_lt_top.ne)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun w hw => ?_))
    have hw_pos : 0 < w := hw.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hw_pos, div_le_iff₀ hw_pos]
    -- By MVT on `t ↦ exp(-t)` between `min (p w²) (q w²)` and `max (p w²) (q w²)`:
    have hexp_lip : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
      intro a b ha hb
      wlog hab : a ≤ b generalizing a b
      · rw [abs_sub_comm, abs_sub_comm a b]; exact this b a hb ha (le_of_not_ge hab)
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => Real.exp (-t))
          (fun t => -Real.exp (-t)) hlt
          (Continuous.continuousOn (by fun_prop))
          (fun t _ => ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).congr_deriv (by ring))
        have hdiff : Real.exp (-b) - Real.exp (-a) = -Real.exp (-ξ) * (b - a) := by
          have := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope; linarith
        rw [abs_sub_comm, hdiff, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_sub_comm]
        have hle1 : Real.exp (-ξ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hξ.1])
        exact mul_le_of_le_one_left (abs_nonneg _) hle1
    have h1 := hexp_lip (p * w ^ 2) (q * w ^ 2) (by positivity) (by positivity)
    have hrew1 : -(p * w ^ 2) = -p * w ^ 2 := by ring
    have hrew2 : -(q * w ^ 2) = -q * w ^ 2 := by ring
    rw [hrew1, hrew2] at h1
    have h2 : |p * w ^ 2 - q * w ^ 2| = |p - q| * w ^ 2 := by
      rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg w)]
    rw [h2] at h1
    have hw2 : w ^ 2 ≤ w := by nlinarith [hw.1, hw.2]
    exact h1.trans (mul_le_mul_of_nonneg_left hw2 (abs_nonneg _))
  · -- On `(1, ∞)`, bounded by `exp(-p w²) + exp(-q w²)`.
    have hcont : ContinuousOn (fun w : ℝ => (Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)) / w) (Ioi 1) := by
      intro w hw
      exact (((Continuous.continuousAt (by fun_prop)).div continuousAt_id
        (ne_of_gt (lt_trans zero_lt_one hw)))).continuousWithinAt
    refine ((integrable_exp_neg_mul_sq hp).add (integrable_exp_neg_mul_sq hq)).integrableOn.mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w hw => ?_))
    have hw1 : 1 < w := hw
    have hw_pos : 0 < w := lt_trans zero_lt_one hw1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hw_pos]
    dsimp only [Pi.add_apply]
    calc |Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w
        ≤ |Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hw1.le
      _ = |Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| := div_one _
      _ ≤ |Real.exp (-p * w ^ 2)| + |Real.exp (-q * w ^ 2)| := abs_sub _ _
      _ = Real.exp (-p * w ^ 2) + Real.exp (-q * w ^ 2) := by
          rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]

/-- **Frullani's Gaussian Integral:**
For `p, q > 0`, `∫_{w > 0} (|exp(-p w²) - exp(-q w²)| / w) dw = (1 / 2) * |log(q / p)|`. -/
theorem frullani_gaussian {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ w in Ioi (0 : ℝ), |Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w =
      (1 / 2) * |Real.log (q / p)| := by
  -- Reduce to `p ≤ q` by symmetry.
  wlog hpq : p ≤ q generalizing p q
  · have h := this hq hp (le_of_not_ge hpq)
    have hlog : |Real.log (p / q)| = |Real.log (q / p)| := by
      rw [← inv_div q p, Real.log_inv, abs_neg]
    rw [hlog] at h
    convert h using 1
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ => by rw [abs_sub_comm]
  -- Now `0 < p ≤ q`, so `|exp(-p w²) - exp(-q w²)| = exp(-p w²) - exp(-q w²)`.
  have hpos_int : ∫ w in Ioi (0 : ℝ), |Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w =
      ∫ w in Ioi (0 : ℝ), (Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)) / w := by
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg w])))]
  rw [hpos_int, abs_of_nonneg (Real.log_nonneg ((one_le_div hp).mpr hpq))]
  -- Define `J(b) = ∫_{w > 0} (exp(-p w²) - exp(-b w²)) / w` and differentiate in `b > 0`.
  let J : ℝ → ℝ := fun b => ∫ w in Ioi (0 : ℝ), (Real.exp (-p * w ^ 2) - Real.exp (-b * w ^ 2)) / w
  have hJ' : ∀ b > 0, HasDerivAt J (1 / (2 * b)) b := by
    intro b hb
    let F : ℝ → ℝ → ℝ := fun x w => (Real.exp (-p * w ^ 2) - Real.exp (-x * w ^ 2)) / w
    let F' : ℝ → ℝ → ℝ := fun x w => w * Real.exp (-x * w ^ 2)
    let bound : ℝ → ℝ := fun w => w * Real.exp (-(b / 2) * w ^ 2)
    have hs : Ioi (b / 2) ∈ 𝓝 b := Ioi_mem_nhds (by linarith)
    have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) volume :=
      ((integrable_pow_mul_exp_neg_mul_sq 1 (by linarith : 0 < b / 2)).congr
        (Eventually.of_forall fun w => by dsimp only [bound]; rw [pow_one])).integrableOn
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0 : ℝ))) (F := F) (F' := F') (bound := bound) hs
      (Eventually.of_forall fun x =>
        (ContinuousOn.aestronglyMeasurable (fun w hw =>
          ((Continuous.continuousAt (by fun_prop)).div continuousAt_id (ne_of_gt hw)).continuousWithinAt)
          measurableSet_Ioi))
      (integrableOn_frullani_gaussian hp hb)
      (Continuous.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w hw x hx => by
        dsimp [F', bound]
        rw [abs_of_pos (mul_pos hw (Real.exp_pos _))]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hx.out, sq_nonneg w])) hw.out.le))
      hbound_int
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w hw x _ => by
        dsimp [F, F']
        have hwne : w ≠ 0 := ne_of_gt hw
        have hsq : HasDerivAt (fun t : ℝ => -t * w ^ 2) (-w ^ 2) x :=
          ((hasDerivAt_id x).neg.mul_const (w ^ 2)).congr_deriv (by ring)
        have hexp := (Real.hasDerivAt_exp (-x * w ^ 2)).comp x hsq
        have hnum := (hasDerivAt_const x (Real.exp (-p * w ^ 2))).sub hexp
        refine (hnum.div_const w).congr_deriv ?_
        field_simp [hwne]; ring))
    have heval := setIntegral_Ioi_mul_exp_neg_sq hb 0
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, Real.exp_zero] at heval
    exact hderiv.2.congr_deriv heval
  -- Compare `J(b)` with `(1/2) log(b / p)` on `[p, q]`.
  let K : ℝ → ℝ := fun b => J b - (1 / 2) * Real.log (b / p)
  have hK' : ∀ b ∈ Icc p q, HasDerivAt K 0 b := by
    intro b hb
    have hb_pos : 0 < b := lt_of_lt_of_le hp hb.1
    have hlog : HasDerivAt (fun t : ℝ => (1 / 2) * Real.log (t / p)) (1 / (2 * b)) b := by
      have h1 : HasDerivAt (fun t : ℝ => t / p) (1 / p) b :=
        ((hasDerivAt_id b).div_const p).congr_deriv (by ring)
      have h2 := (h1.log (div_ne_zero hb_pos.ne' hp.ne')).const_mul (1 / 2 : ℝ)
      refine h2.congr_deriv ?_
      field_simp [hb_pos.ne', hp.ne']
    exact ((hJ' b hb_pos).sub hlog).congr_deriv (by ring)
  have hK_const : K q = K p := by
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · rfl
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope K (fun _ => 0) hlt
        (fun b hb => (hK' b hb).continuousAt.continuousWithinAt)
        (fun b hb => hK' b ⟨hb.1.le, hb.2.le⟩)
      have := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope
      linarith
  have hKp : K p = 0 := by simp [K, J, div_self hp.ne']
  rw [hKp] at hK_const
  dsimp [K, J] at hK_const
  linarith

/-! ## 4. Complex Noise-Operator Product Norm Bound (for `erf_lin`) -/

/-- Exact complex action of `T_r` on `e^{i w Y}`:
`T_r[cos(w Y)] + i T_r[sin(w Y)] = ∏_j (cos(w a_j) + i r sin(w a_j) sgn(x_j))`. -/
private lemma T_cexp_radSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (r w : ℝ) (x : ι → Bool) :
    (T r (fun y => Real.cos (w * radSum a y)) x : ℂ) +
      (T r (fun y => Real.sin (w * radSum a y)) x : ℂ) * Complex.I =
      ∏ j : ι, ((Real.cos (w * a j) : ℂ) + (r * Real.sin (w * a j) * sgn (x j) : ℂ) * Complex.I) := by
  unfold T
  have hker : ∀ y : ι → Bool,
      ((∏ j : ι, kfac r (x j) (y j) : ℝ) : ℂ) *
        ((Real.cos (w * radSum a y) : ℂ) + (Real.sin (w * radSum a y) : ℂ) * Complex.I) =
      ∏ j : ι, ((kfac r (x j) (y j) : ℂ) *
        ((Real.cos (w * a j) : ℂ) + (Real.sin (w * a j) * sgn (y j) : ℂ) * Complex.I)) := by
    intro y
    have hcexp : ((Real.cos (w * radSum a y) : ℂ) + (Real.sin (w * radSum a y) : ℂ) * Complex.I) =
        Complex.exp ((w * radSum a y : ℝ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hcexp]
    have hsum_exp : Complex.exp ((w * radSum a y : ℝ) * Complex.I) =
        ∏ j : ι, Complex.exp ((w * a j * sgn (y j) : ℝ) * Complex.I) := by
      unfold radSum
      rw [← Complex.exp_sum, Finset.mul_sum]
      congr 1; push_cast; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_exp, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    cases y j <;> simp [sgn]
  have hlhs : ((∑ y : ι → Bool, (∏ i, kfac r (x i) (y i)) * Real.cos (w * radSum a y) : ℝ) : ℂ) +
      ((∑ y : ι → Bool, (∏ i, kfac r (x i) (y i)) * Real.sin (w * radSum a y) : ℝ) : ℂ) * Complex.I =
      ∑ y : ι → Bool, ((∏ i, kfac r (x i) (y i) : ℝ) : ℂ) *
        ((Real.cos (w * radSum a y) : ℂ) + (Real.sin (w * radSum a y) : ℂ) * Complex.I) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hlhs]
  simp_rw [hker]
  let g : ι → Bool → ℂ := fun j b =>
    (kfac r (x j) b : ℂ) * ((Real.cos (w * a j) : ℂ) + (Real.sin (w * a j) * sgn b : ℂ) * Complex.I)
  change ∑ y : ι → Bool, ∏ j : ι, g j (y j) = _
  rw [← Fintype.prod_sum g]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  dsimp [g]
  cases x j <;> simp only [kfac, sgn, ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_ofNat] <;> ring

/-- Exact norm-squared of `T_r[e^{i w Y}](x)` (independent of `x`!):
`T_r[cos(w Y)](x)² + T_r[sin(w Y)](x)² = ∏_j (1 - (1 - r²) sin²(w a_j))`. -/
lemma T_cos_sq_add_T_sin_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (r w : ℝ) (x : ι → Bool) :
    T r (fun y => Real.cos (w * radSum a y)) x ^ 2 +
      T r (fun y => Real.sin (w * radSum a y)) x ^ 2 =
      ∏ j : ι, (1 - (1 - r ^ 2) * Real.sin (w * a j) ^ 2) := by
  have h := congrArg Complex.normSq (T_cexp_radSum a r w x)
  have hlhs : Complex.normSq ((T r (fun y => Real.cos (w * radSum a y)) x : ℂ) +
      (T r (fun y => Real.sin (w * radSum a y)) x : ℂ) * Complex.I) =
      T r (fun y => Real.cos (w * radSum a y)) x ^ 2 +
        T r (fun y => Real.sin (w * radSum a y)) x ^ 2 := by
    rw [Complex.normSq_apply]
    simp [sq]
  rw [hlhs, map_prod] at h
  rw [h]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im, zero_add]
  have hsgn2 : sgn (x j) ^ 2 = 1 := by cases x j <;> simp [sgn]
  have hsc := Real.sin_sq_add_cos_sq (w * a j)
  nlinarith [hsgn2, hsc]

/-- Exact cross-inner-product identity:
`E[T_r[cos(w Y)] cos(r w Y) + T_r[sin(w Y)] sin(r w Y)] = ∏_j (cos(w a_j) cos(r w a_j) + r sin(w a_j) sin(r w a_j))`. -/
lemma E_T_cross_trig {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (r w : ℝ) :
    E (fun x => T r (fun y => Real.cos (w * radSum a y)) x * Real.cos (r * w * radSum a x) +
                T r (fun y => Real.sin (w * radSum a y)) x * Real.sin (r * w * radSum a x)) =
      ∏ j : ι, (Real.cos (w * a j) * Real.cos (r * w * a j) +
                r * Real.sin (w * a j) * Real.sin (r * w * a j)) := by
  have hpt : ∀ x : ι → Bool,
      ((T r (fun y => Real.cos (w * radSum a y)) x * Real.cos (r * w * radSum a x) +
        T r (fun y => Real.sin (w * radSum a y)) x * Real.sin (r * w * radSum a x) : ℝ)) =
      (∏ j : ι, (((Real.cos (w * a j) * Real.cos (r * w * a j) +
                    r * Real.sin (w * a j) * Real.sin (r * w * a j) : ℝ) : ℂ) +
                  (((r * Real.sin (w * a j) * Real.cos (r * w * a j) -
                    Real.cos (w * a j) * Real.sin (r * w * a j)) * sgn (x j) : ℝ) : ℂ) * Complex.I)).re := by
    intro x
    have h1 := T_cexp_radSum a r w x
    have h2 : ((Real.cos (r * w * radSum a x) : ℂ) - (Real.sin (r * w * radSum a x) : ℂ) * Complex.I) =
        ∏ j : ι, ((Real.cos (r * w * a j) : ℂ) - (Real.sin (r * w * a j) * sgn (x j) : ℂ) * Complex.I) := by
      have hcexp : ((Real.cos (r * w * radSum a x) : ℂ) - (Real.sin (r * w * radSum a x) : ℂ) * Complex.I) =
          Complex.exp ((-(r * w * radSum a x) : ℝ) * Complex.I) := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
        simp only [Complex.ofReal_neg]; ring
      rw [hcexp]
      have hsum_exp : Complex.exp ((-(r * w * radSum a x) : ℝ) * Complex.I) =
          ∏ j : ι, Complex.exp ((-(r * w * a j * sgn (x j)) : ℝ) * Complex.I) := by
        unfold radSum
        rw [← Complex.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        congr 1; push_cast; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum_exp]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      cases x j <;> simp only [sgn, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg,
        neg_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_one] <;> ring
    have hmul := congrArg₂ (· * ·) h1 h2
    rw [← Finset.prod_mul_distrib] at hmul
    have hfac : ∀ j : ι,
        (((Real.cos (w * a j) : ℂ) + (r * Real.sin (w * a j) * sgn (x j) : ℂ) * Complex.I) *
         ((Real.cos (r * w * a j) : ℂ) - (Real.sin (r * w * a j) * sgn (x j) : ℂ) * Complex.I)) =
        (((Real.cos (w * a j) * Real.cos (r * w * a j) +
           r * Real.sin (w * a j) * Real.sin (r * w * a j) : ℝ) : ℂ) +
         (((r * Real.sin (w * a j) * Real.cos (r * w * a j) -
           Real.cos (w * a j) * Real.sin (r * w * a j)) * sgn (x j) : ℝ) : ℂ) * Complex.I) := by
      intro j
      have hsgn2 : (sgn (x j) : ℂ) * (sgn (x j) : ℂ) = 1 := by cases x j <;> simp [sgn]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
      calc ((Real.cos (w * a j) : ℂ) + (r : ℂ) * Real.sin (w * a j) * sgn (x j) * Complex.I) *
           ((Real.cos (r * w * a j) : ℂ) - Real.sin (r * w * a j) * sgn (x j) * Complex.I)
          = (Real.cos (w * a j) : ℂ) * Real.cos (r * w * a j) -
            (r : ℂ) * Real.sin (w * a j) * Real.sin (r * w * a j) * ((sgn (x j) : ℂ) * (sgn (x j) : ℂ)) * Complex.I ^ 2 +
            ((r : ℂ) * Real.sin (w * a j) * Real.cos (r * w * a j) -
             Real.cos (w * a j) * Real.sin (r * w * a j)) * sgn (x j) * Complex.I := by ring
        _ = _ := by rw [hsgn2, hI2]; ring
    simp_rw [hfac] at hmul
    have hre := congrArg Complex.re hmul
    rw [← hre]
    simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im, Complex.mul_im]
    ring
  simp_rw [hpt]
  unfold E
  rw [← Complex.re_sum]
  let g : ι → Bool → ℂ := fun j b =>
    (((Real.cos (w * a j) * Real.cos (r * w * a j) +
       r * Real.sin (w * a j) * Real.sin (r * w * a j) : ℝ) : ℂ) +
     (((r * Real.sin (w * a j) * Real.cos (r * w * a j) -
       Real.cos (w * a j) * Real.sin (r * w * a j)) * sgn b : ℝ) : ℂ) * Complex.I)
  change (∑ x : ι → Bool, ∏ j : ι, g j (x j)).re / 2 ^ Fintype.card ι = _
  rw [← Fintype.prod_sum g]
  have hcoord : ∀ j : ι,
      ∑ b : Bool, g j b =
      ((2 * (Real.cos (w * a j) * Real.cos (r * w * a j) +
             r * Real.sin (w * a j) * Real.sin (r * w * a j)) : ℝ) : ℂ) := by
    intro j; rw [Fintype.sum_bool]; dsimp [g]
    simp only [sgn, ite_true, Bool.false_eq_true, ite_false, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_ofNat]
    ring
  simp_rw [hcoord, ← Complex.ofReal_prod, Complex.ofReal_re, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]
  have h2ne : (2 : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ two_ne_zero
  exact mul_div_cancel_left₀ _ h2ne

/-- **Discretization `L²` norm bound (Section 5.6, Eq. `‖D_w‖₂²`):**
`E[(T_r[sin(w Y)] - e^{-ω v w² / 2} sin(r w Y))²] ≤ ∏ A(w a_j) - 2 e^{-ω v w² / 2} ∏ B(w a_j) + e^{-ω v w²}`. -/
theorem E_T_sin_sub_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (r w : ℝ) :
    let ω := 1 - r ^ 2
    let v := pow_sum a 2
    E (fun x => (T r (fun y => Real.sin (w * radSum a y)) x -
        Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * radSum a x)) ^ 2) ≤
      (∏ j : ι, (1 - ω * Real.sin (w * a j) ^ 2)) -
      2 * Real.exp (-(ω * v * w ^ 2 / 2)) *
        (∏ j : ι, (Real.cos (w * a j) * Real.cos (r * w * a j) +
                   r * Real.sin (w * a j) * Real.sin (r * w * a j))) +
      Real.exp (-(ω * v * w ^ 2)) := by
  intro ω v
  set e0 : ℝ := Real.exp (-(ω * v * w ^ 2 / 2))
  have he0_sq : e0 ^ 2 = Real.exp (-(ω * v * w ^ 2)) := by
    dsimp [e0]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hle_both :
      E (fun x => (T r (fun y => Real.sin (w * radSum a y)) x - e0 * Real.sin (r * w * radSum a x)) ^ 2) ≤
      E (fun x => (T r (fun y => Real.cos (w * radSum a y)) x - e0 * Real.cos (r * w * radSum a x)) ^ 2 +
                  (T r (fun y => Real.sin (w * radSum a y)) x - e0 * Real.sin (r * w * radSum a x)) ^ 2) :=
    E_mono fun x => by linarith [sq_nonneg (T r (fun y => Real.cos (w * radSum a y)) x - e0 * Real.cos (r * w * radSum a x))]
  refine hle_both.trans (le_of_eq ?_)
  have hexpand : ∀ x : ι → Bool,
      (T r (fun y => Real.cos (w * radSum a y)) x - e0 * Real.cos (r * w * radSum a x)) ^ 2 +
      (T r (fun y => Real.sin (w * radSum a y)) x - e0 * Real.sin (r * w * radSum a x)) ^ 2 =
      (T r (fun y => Real.cos (w * radSum a y)) x ^ 2 + T r (fun y => Real.sin (w * radSum a y)) x ^ 2) +
      (-2 * e0) * (T r (fun y => Real.cos (w * radSum a y)) x * Real.cos (r * w * radSum a x) +
                   T r (fun y => Real.sin (w * radSum a y)) x * Real.sin (r * w * radSum a x)) +
      e0 ^ 2 := fun x => by
    have hsc := Real.sin_sq_add_cos_sq (r * w * radSum a x)
    nlinarith [hsc]
  simp_rw [hexpand, T_cos_sq_add_T_sin_sq]
  rw [E_add, E_add, E_const, E_smul, E_const, E_T_cross_trig, he0_sq]
  dsimp [ω, e0]; ring

/-! ## 5. Finite Taylor Bounds for `cos` and One-Sided `u⁶` Remainders `K_A, K_B` -/

section TaylorCos

private lemma sin_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ t := by
  let f : ℝ → ℝ := fun x => x - Real.sin x
  have hf' : ∀ x, HasDerivAt f (1 - Real.cos x) x := fun x =>
    (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)
  have hmono : Monotone f := monotone_of_deriv_nonneg (fun x => (hf' x).differentiableAt)
    (fun x => by rw [(hf' x).deriv]; linarith [Real.cos_le_one x])
  have h0 : f 0 = 0 := by simp [f]
  have := hmono ht; dsimp [f] at this; linarith

private lemma cos_ge_poly2 {t : ℝ} (ht : 0 ≤ t) : 1 - t ^ 2 / 2 ≤ Real.cos t := by
  let f : ℝ → ℝ := fun x => Real.cos x - (1 - x ^ 2 / 2)
  have hf' : ∀ x, HasDerivAt f (x - Real.sin x) x := fun x => by
    have h2 : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2) (-x) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by simp)
    exact ((Real.hasDerivAt_cos x).sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (hf' x).continuousAt).continuousOn
      (fun x _ => (hf' x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [interior_Ici] at hx; rw [(hf' x).deriv]; linarith [sin_le_self_of_nonneg hx.le])
  have h0 : f 0 = 0 := by simp [f]
  have := hmono Set.self_mem_Ici ht ht; rw [h0] at this; dsimp [f] at this; linarith

private lemma sin_ge_poly3 {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  let f : ℝ → ℝ := fun x => Real.sin x - (x - x ^ 3 / 6)
  have hf' : ∀ x, HasDerivAt f (Real.cos x - (1 - x ^ 2 / 2)) x := fun x => by
    have h3 : HasDerivAt (fun z : ℝ => z - z ^ 3 / 6) (1 - x ^ 2 / 2) x :=
      ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).congr_deriv (by simp; ring)
    exact (Real.hasDerivAt_sin x).sub h3
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (hf' x).continuousAt).continuousOn
      (fun x _ => (hf' x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [interior_Ici] at hx; rw [(hf' x).deriv]; linarith [cos_ge_poly2 hx.le])
  have h0 : f 0 = 0 := by simp [f]
  have := hmono Set.self_mem_Ici ht ht; rw [h0] at this; dsimp [f] at this; linarith

private lemma cos_le_poly4 {t : ℝ} (ht : 0 ≤ t) : Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  let f : ℝ → ℝ := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x
  have hf' : ∀ x, HasDerivAt f (Real.sin x - (x - x ^ 3 / 6)) x := fun x => by
    have hp : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2 + z ^ 4 / 24) (-x + x ^ 3 / 6) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).congr_deriv (by simp; ring)
    exact (hp.sub (Real.hasDerivAt_cos x)).congr_deriv (by ring)
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (hf' x).continuousAt).continuousOn
      (fun x _ => (hf' x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [interior_Ici] at hx; rw [(hf' x).deriv]; linarith [sin_ge_poly3 hx.le])
  have h0 : f 0 = 0 := by simp [f]
  have := hmono Set.self_mem_Ici ht ht; rw [h0] at this; dsimp [f] at this; linarith

private lemma sin_le_poly5 {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  let f : ℝ → ℝ := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x
  have hf' : ∀ x, HasDerivAt f ((1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) x := fun x => by
    have hp : HasDerivAt (fun z : ℝ => z - z ^ 3 / 6 + z ^ 5 / 120) (1 - x ^ 2 / 2 + x ^ 4 / 24) x :=
      (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).congr_deriv (by simp; ring)
    exact hp.sub (Real.hasDerivAt_sin x)
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (hf' x).continuousAt).continuousOn
      (fun x _ => (hf' x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [interior_Ici] at hx; rw [(hf' x).deriv]; linarith [cos_le_poly4 hx.le])
  have h0 : f 0 = 0 := by simp [f]
  have := hmono Set.self_mem_Ici ht ht; rw [h0] at this; dsimp [f] at this; linarith

private lemma cos_ge_poly6 {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
  let f : ℝ → ℝ := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)
  have hf' : ∀ x, HasDerivAt f ((x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x) x := fun x => by
    have hp : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720)
        (-(x - x ^ 3 / 6 + x ^ 5 / 120)) x :=
      ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).congr_deriv
        (by simp; ring)
    exact ((Real.hasDerivAt_cos x).sub hp).congr_deriv (by ring)
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (hf' x).continuousAt).continuousOn
      (fun x _ => (hf' x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [interior_Ici] at hx; rw [(hf' x).deriv]; linarith [sin_le_poly5 hx.le])
  have h0 : f 0 = 0 := by simp [f]
  have := hmono Set.self_mem_Ici ht ht; rw [h0] at this; dsimp [f] at this; linarith

private lemma sin_ge_poly7 {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ Real.sin t := by
  let f : ℝ → ℝ := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)
  have hf' : ∀ x, HasDerivAt f (Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)) x := fun x => by
    have hp : HasDerivAt (fun z : ℝ => z - z ^ 3 / 6 + z ^ 5 / 120 - z ^ 7 / 5040)
        (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) x :=
      ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).congr_deriv
        (by simp; ring)
    exact (Real.hasDerivAt_sin x).sub hp
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (hf' x).continuousAt).continuousOn
      (fun x _ => (hf' x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [interior_Ici] at hx; rw [(hf' x).deriv]; linarith [cos_ge_poly6 hx.le])
  have h0 : f 0 = 0 := by simp [f]
  have := hmono Set.self_mem_Ici ht ht; rw [h0] at this; dsimp [f] at this; linarith

private lemma cos_le_poly8 {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by
  let f : ℝ → ℝ := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x
  have hf' : ∀ x, HasDerivAt f (Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)) x := fun x => by
    have hp : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 + z ^ 8 / 40320)
        (-(x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)) x :=
      (((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
        ((hasDerivAt_pow 8 x).div_const 40320)).congr_deriv (by simp; ring)
    exact (hp.sub (Real.hasDerivAt_cos x)).congr_deriv (by ring)
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (hf' x).continuousAt).continuousOn
      (fun x _ => (hf' x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [interior_Ici] at hx; rw [(hf' x).deriv]; linarith [sin_ge_poly7 hx.le])
  have h0 : f 0 = 0 := by simp [f]
  have := hmono Set.self_mem_Ici ht ht; rw [h0] at this; dsimp [f] at this; linarith

private lemma log_one_sub_le_cube {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log (1 - x) ≤ -x - x ^ 2 / 2 - x ^ 3 / 3 := by
  let f : ℝ → ℝ := fun t => (-t - t ^ 2 / 2 - t ^ 3 / 3) - Real.log (1 - t)
  have hf' : ∀ t ∈ Icc (0 : ℝ) x, HasDerivAt f (t ^ 3 / (1 - t)) t := by
    intro t ht
    have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
    have hp : HasDerivAt (fun z : ℝ => -z - z ^ 2 / 2 - z ^ 3 / 3) (-1 - t - t ^ 2) t :=
      (((hasDerivAt_id t).neg.sub ((hasDerivAt_pow 2 t).div_const 2)).sub
        ((hasDerivAt_pow 3 t).div_const 3)).congr_deriv (by simp)
    have hlog : HasDerivAt (fun z : ℝ => Real.log (1 - z)) (-1 / (1 - t)) t := by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1mt
      exact h1.congr_deriv (by dsimp only [Pi.sub_apply, id_eq]; ring)
    refine (hp.sub hlog).congr_deriv ?_
    field_simp [h1mt]; ring
  have hmono : MonotoneOn f (Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t ht => (hf' t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (hf' t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht; rw [(hf' t ⟨ht.1.le, ht.2.le⟩).deriv]
        exact div_nonneg (pow_nonneg ht.1.le 3) (by linarith [ht.2]))
  have h0 : f 0 = 0 := by simp [f]
  have := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  rw [h0] at this; dsimp [f] at this; linarith

private lemma neg_log_one_sub_le_cube_rem {y y_max : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ y_max) (hym : y_max < 1) :
    -Real.log (1 - y) ≤ y + y ^ 2 / 2 + y ^ 3 / (3 * (1 - y_max)) := by
  let f : ℝ → ℝ := fun t => (t + t ^ 2 / 2 + t ^ 3 / (3 * (1 - y_max))) + Real.log (1 - t)
  have hf' : ∀ t ∈ Icc (0 : ℝ) y, HasDerivAt f (t ^ 2 * (1 / (1 - y_max) - 1 / (1 - t))) t := by
    intro t ht
    have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
    have h1mm : 1 - y_max ≠ 0 := by linarith
    have hp : HasDerivAt (fun z : ℝ => z + z ^ 2 / 2 + z ^ 3 / (3 * (1 - y_max)))
        (1 + t + t ^ 2 / (1 - y_max)) t := by
      have h3 := (hasDerivAt_pow 3 t).div_const (3 * (1 - y_max))
      refine (((hasDerivAt_id t).add ((hasDerivAt_pow 2 t).div_const 2)).add h3).congr_deriv ?_
      field_simp [h1mm]; ring
    have hlog : HasDerivAt (fun z : ℝ => Real.log (1 - z)) (-1 / (1 - t)) t := by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1mt
      exact h1.congr_deriv (by dsimp only [Pi.sub_apply, id_eq]; ring)
    refine (hp.add hlog).congr_deriv ?_
    field_simp [h1mt, h1mm]; ring
  have hmono : MonotoneOn f (Icc 0 y) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
      (fun t ht => (hf' t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (hf' t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht; rw [(hf' t ⟨ht.1.le, ht.2.le⟩).deriv]
        have h1mt : 0 < 1 - t := by linarith [ht.2]
        have h1mm : 0 < 1 - y_max := by linarith
        have hdiv : 1 / (1 - t) ≤ 1 / (1 - y_max) := one_div_le_one_div_of_le h1mm (by linarith [ht.2])
        exact mul_nonneg (sq_nonneg t) (by linarith))
  have h0 : f 0 = 0 := by simp [f]
  have := hmono ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0
  rw [h0] at this; dsimp [f] at this; linarith

/-- Closed-form `R_A(u)` upper bound (Proposition 5.6, `closed_form_u6_consts_arb`):
for `r ∈ (0, 1)`, `ω = 1 - r²`, `c_{A,4} = ω (3 r² - 1) / 6`, `0 ≤ u ≤ u₁`, and `1 - u₁²/3 > 0`:
`log(1 - ω sin² u) + ω u² - c_{A,4} u⁴ ≤ K_A(r, u₁) u⁶`. -/
theorem remainder_A_le {r u₁ u : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ u₁) (hu1_cond : 0 < 1 - u₁ ^ 2 / 3) :
    let ω := 1 - r ^ 2
    let cA4 := ω * (3 * r ^ 2 - 1) / 6
    let KA_val := ω * (u₁ ^ 2 / 315 - 2 / 45) + ω ^ 2 / 3 - ω ^ 3 / 3 * (1 - u₁ ^ 2 / 3) ^ 3
    0 < 1 - ω * Real.sin u ^ 2 ∧
    Real.log (1 - ω * Real.sin u ^ 2) + ω * u ^ 2 - cA4 * u ^ 4 ≤ KA_val * u ^ 6 := by
  intro ω cA4 KA_val
  have hω0 : 0 < ω := by dsimp [ω]; nlinarith
  have hω1 : ω < 1 := by dsimp [ω]; nlinarith
  set s : ℝ := Real.sin u ^ 2
  have hs0 : 0 ≤ s := sq_nonneg _
  have hs1 : s ≤ 1 := by
    have := Real.sin_sq_add_cos_sq u; dsimp [s]; nlinarith [sq_nonneg (Real.cos u)]
  have h1mωs : 0 < 1 - ω * s := by nlinarith
  refine ⟨h1mωs, ?_⟩
  have hs_eq : s = (1 - Real.cos (2 * u)) / 2 := by
    have hsc := Real.sin_sq_add_cos_sq u
    dsimp [s]; rw [Real.cos_two_mul']; linarith
  have h2u : 0 ≤ 2 * u := by linarith
  have hc2 := cos_ge_poly2 h2u
  have hc4 := cos_le_poly4 h2u
  have hc8 := cos_le_poly8 h2u
  have hs_le_u2 : s ≤ u ^ 2 := by rw [hs_eq]; linarith
  have hs_ge_u4 : u ^ 2 - u ^ 4 / 3 ≤ s := by rw [hs_eq]; linarith
  have hs_ge_u8 : u ^ 2 - u ^ 4 / 3 + 2 / 45 * u ^ 6 - 1 / 315 * u ^ 8 ≤ s := by
    rw [hs_eq]; linarith
  have hu2_le : u ^ 2 ≤ u₁ ^ 2 := sq_le_sq' (by linarith) hu1
  have hrem1 : (2 / 45 - u₁ ^ 2 / 315) * u ^ 6 ≤ s - u ^ 2 + u ^ 4 / 3 := by
    have : u ^ 8 ≤ u₁ ^ 2 * u ^ 6 := by
      have h := mul_le_mul_of_nonneg_right hu2_le (pow_nonneg hu0 6)
      linarith [show u ^ 2 * u ^ 6 = u ^ 8 by ring]
    linarith
  have hrem2 : -(2 / 3) * u ^ 6 ≤ s ^ 2 - u ^ 4 := by
    have hsum : s + u ^ 2 ≤ 2 * u ^ 2 := by linarith
    have hdiff : -(u ^ 4 / 3) ≤ s - u ^ 2 := by linarith
    have hneg : 0 ≤ u ^ 2 - s := by linarith
    have hmul : (u ^ 2 - s) * (s + u ^ 2) ≤ (u ^ 4 / 3) * (2 * u ^ 2) :=
      mul_le_mul (by linarith) hsum (by positivity) (by positivity)
    linarith [show (u ^ 2 - s) * (s + u ^ 2) = u ^ 4 - s ^ 2 by ring,
      show (u ^ 4 / 3) * (2 * u ^ 2) = (2 / 3) * u ^ 6 by ring]
  have hrem3 : (1 - u₁ ^ 2 / 3) ^ 3 * u ^ 6 ≤ s ^ 3 := by
    have h1 : (1 - u₁ ^ 2 / 3) * u ^ 2 ≤ s := by
      have hu4 : u ^ 4 ≤ u₁ ^ 2 * u ^ 2 := by
        have := mul_le_mul_of_nonneg_right hu2_le (sq_nonneg u)
        linarith [show u ^ 2 * u ^ 2 = u ^ 4 by ring]
      linarith
    have hcube := pow_le_pow_left₀ (mul_nonneg hu1_cond.le (sq_nonneg u)) h1 3
    rw [mul_pow] at hcube
    linarith [show (u ^ 2) ^ 3 = u ^ 6 by ring]
  have hlog := log_one_sub_le_cube (mul_nonneg hω0.le hs0) (by linarith : ω * s < 1)
  have hcA4_eq : cA4 = ω / 3 - ω ^ 2 / 2 := by dsimp [cA4, ω]; ring
  have hcombine : -ω * s - (ω * s) ^ 2 / 2 - (ω * s) ^ 3 / 3 + ω * u ^ 2 - cA4 * u ^ 4 =
      -ω * (s - u ^ 2 + u ^ 4 / 3) - (ω ^ 2 / 2) * (s ^ 2 - u ^ 4) - (ω ^ 3 / 3) * s ^ 3 := by
    rw [hcA4_eq]; ring
  have hb1 : -ω * (s - u ^ 2 + u ^ 4 / 3) ≤ ω * (u₁ ^ 2 / 315 - 2 / 45) * u ^ 6 := by
    have := mul_le_mul_of_nonneg_left hrem1 hω0.le
    linarith
  have hb2 : -(ω ^ 2 / 2) * (s ^ 2 - u ^ 4) ≤ (ω ^ 2 / 3) * u ^ 6 := by
    have := mul_le_mul_of_nonneg_left hrem2 (div_nonneg (sq_nonneg ω) (by norm_num : (0 : ℝ) ≤ 2))
    linarith
  have hb3 : -(ω ^ 3 / 3) * s ^ 3 ≤ -(ω ^ 3 / 3) * (1 - u₁ ^ 2 / 3) ^ 3 * u ^ 6 := by
    have := mul_le_mul_of_nonneg_left hrem3 (div_nonneg (pow_nonneg hω0.le 3) (by norm_num : (0 : ℝ) ≤ 3))
    linarith
  dsimp [KA_val]
  linarith

/-- Closed-form `-R_B(u)` upper bound (Proposition 5.6, `closed_form_u6_consts_arb`):
for `r ∈ (0, 1)`, `0 ≤ u ≤ u₁`, `a₄ ≥ a₆ u₁²`, and `a₂ u₁² < 1`:
`-log(B(u)) - (ω/2) u² + c_{B,4} u⁴ ≤ K_B(r, u₁) u⁶`. -/
theorem neg_remainder_B_le {r u₁ u : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ u₁)
    (ha46 : 30 * (1 + 3 * r ^ 2) ≥ (1 + 10 * r ^ 2 + 5 * r ^ 4) * u₁ ^ 2)
    (hy_lt1 : ((1 - r ^ 2) / 2) * u₁ ^ 2 < 1) :
    let ω := 1 - r ^ 2
    let a2 := ω / 2
    let a4 := ω * (1 + 3 * r ^ 2) / 24
    let a6 := ω * (1 + 10 * r ^ 2 + 5 * r ^ 4) / 720
    let cB4 := ω * (3 * r ^ 2 - 1) / 12
    let B_u := Real.cos u * Real.cos (r * u) + r * Real.sin u * Real.sin (r * u)
    let KB_val := a6 - a2 * a4 + (a4 ^ 2 + 2 * a2 * a6) / 2 * u₁ ^ 2 +
      a6 ^ 2 / 2 * u₁ ^ 6 + a2 ^ 3 / (3 * (1 - a2 * u₁ ^ 2))
    0 < B_u ∧ -Real.log B_u - a2 * u ^ 2 + cB4 * u ^ 4 ≤ KB_val * u ^ 6 := by
  intro ω a2 a4 a6 cB4 B_u KB_val
  have hω0 : 0 < ω := by dsimp [ω]; nlinarith
  have ha2_nn : 0 ≤ a2 := by dsimp [a2]; linarith
  have ha4_nn : 0 ≤ a4 := by dsimp [a4]; positivity
  have ha6_nn : 0 ≤ a6 := by dsimp [a6]; positivity
  have hu1_nn : 0 ≤ u₁ := hu0.trans hu1
  have hu2_le : u ^ 2 ≤ u₁ ^ 2 := sq_le_sq' (by linarith) hu1
  -- Rewrite `B_u = ((1+r)/2) cos((1-r) u) + ((1-r)/2) cos((1+r) u)`.
  have hB_eq : B_u = ((1 + r) / 2) * Real.cos ((1 - r) * u) + ((1 - r) / 2) * Real.cos ((1 + r) * u) := by
    dsimp [B_u]
    have h1 : (1 - r) * u = u - r * u := by ring
    have h2 : (1 + r) * u = u + r * u := by ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
  set y : ℝ := 1 - B_u
  have hy0 : 0 ≤ y := by
    dsimp [y]; rw [hB_eq]
    have h1 := Real.cos_le_one ((1 - r) * u)
    have h2 := Real.cos_le_one ((1 + r) * u)
    nlinarith
  have hc6_m := cos_ge_poly6 (mul_nonneg (by linarith : 0 ≤ 1 - r) hu0)
  have hc6_p := cos_ge_poly6 (mul_nonneg (by linarith : 0 ≤ 1 + r) hu0)
  have hy_ub_poly : y ≤ a2 * u ^ 2 - a4 * u ^ 4 + a6 * u ^ 6 := by
    dsimp [y, a2, a4, a6, ω]; rw [hB_eq]
    have h1 : 0 ≤ (1 + r) / 2 := by linarith
    have h2 : 0 ≤ (1 - r) / 2 := by linarith
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hc6_m h1) (mul_le_mul_of_nonneg_left hc6_p h2)
    have hpoly :
        ((1 + r) / 2) * (1 - ((1 - r) * u) ^ 2 / 2 + ((1 - r) * u) ^ 4 / 24 - ((1 - r) * u) ^ 6 / 720) +
        ((1 - r) / 2) * (1 - ((1 + r) * u) ^ 2 / 2 + ((1 + r) * u) ^ 4 / 24 - ((1 + r) * u) ^ 6 / 720) =
        1 - ((1 - r ^ 2) / 2 * u ^ 2 - (1 - r ^ 2) * (1 + 3 * r ^ 2) / 24 * u ^ 4 +
             (1 - r ^ 2) * (1 + 10 * r ^ 2 + 5 * r ^ 4) / 720 * u ^ 6) := by ring
    linarith
  have ha4_ge_a6 : a6 * u₁ ^ 2 ≤ a4 := by
    dsimp [a4, a6]; nlinarith [hω0]
  have hy_le_a2u2 : y ≤ a2 * u ^ 2 := by
    have : a6 * u ^ 6 ≤ a4 * u ^ 4 := by
      calc a6 * u ^ 6 = (a6 * u ^ 2) * u ^ 4 := by ring
        _ ≤ (a6 * u₁ ^ 2) * u ^ 4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu2_le ha6_nn) (pow_nonneg hu0 4)
        _ ≤ a4 * u ^ 4 := mul_le_mul_of_nonneg_right ha4_ge_a6 (pow_nonneg hu0 4)
    linarith
  have hy_le_max : y ≤ a2 * u₁ ^ 2 := hy_le_a2u2.trans (mul_le_mul_of_nonneg_left hu2_le ha2_nn)
  have hB_pos : 0 < B_u := by dsimp [y, a2, ω] at hy_le_max; linarith
  refine ⟨hB_pos, ?_⟩
  have hlog := neg_log_one_sub_le_cube_rem hy0 hy_le_max hy_lt1
  rw [show 1 - y = B_u by dsimp [y]; ring] at hlog
  -- Bound `y²` and `y³` cleanly.
  have hy2 : y ^ 2 ≤ a2 ^ 2 * u ^ 4 - 2 * a2 * a4 * u ^ 6 +
      (a4 ^ 2 + 2 * a2 * a6) * u₁ ^ 2 * u ^ 6 + a6 ^ 2 * u₁ ^ 6 * u ^ 6 := by
    have hsq := pow_le_pow_left₀ hy0 hy_ub_poly 2
    have hexp : (a2 * u ^ 2 - a4 * u ^ 4 + a6 * u ^ 6) ^ 2 =
        a2 ^ 2 * u ^ 4 - 2 * a2 * a4 * u ^ 6 + (a4 ^ 2 + 2 * a2 * a6) * u ^ 8 -
        2 * a4 * a6 * u ^ 10 + a6 ^ 2 * u ^ 12 := by ring
    have hu8 : u ^ 8 ≤ u₁ ^ 2 * u ^ 6 := by
      have := mul_le_mul_of_nonneg_right hu2_le (pow_nonneg hu0 6)
      linarith [show u ^ 2 * u ^ 6 = u ^ 8 by ring]
    have hu12 : u ^ 12 ≤ u₁ ^ 6 * u ^ 6 := by
      have h6 : u ^ 6 ≤ u₁ ^ 6 := pow_le_pow_left₀ hu0 hu1 6
      have := mul_le_mul_of_nonneg_right h6 (pow_nonneg hu0 6)
      linarith [show u ^ 6 * u ^ 6 = u ^ 12 by ring]
    have hdrop : 0 ≤ 2 * a4 * a6 * u ^ 10 := by positivity
    have hterm1 : (a4 ^ 2 + 2 * a2 * a6) * u ^ 8 ≤ (a4 ^ 2 + 2 * a2 * a6) * (u₁ ^ 2 * u ^ 6) :=
      mul_le_mul_of_nonneg_left hu8 (by positivity)
    have hterm2 : a6 ^ 2 * u ^ 12 ≤ a6 ^ 2 * (u₁ ^ 6 * u ^ 6) :=
      mul_le_mul_of_nonneg_left hu12 (sq_nonneg _)
    linarith
  have hy3 : y ^ 3 ≤ a2 ^ 3 * u ^ 6 := by
    have h := pow_le_pow_left₀ hy0 hy_le_a2u2 3
    rw [mul_pow] at h
    linarith [show (u ^ 2) ^ 3 = u ^ 6 by ring]
  have h1m : 0 < 3 * (1 - a2 * u₁ ^ 2) := by dsimp [a2, ω]; linarith
  have hy3_div : y ^ 3 / (3 * (1 - a2 * u₁ ^ 2)) ≤ a2 ^ 3 / (3 * (1 - a2 * u₁ ^ 2)) * u ^ 6 := by
    have := div_le_div_of_nonneg_right hy3 h1m.le
    linarith [show a2 ^ 3 * u ^ 6 / (3 * (1 - a2 * u₁ ^ 2)) =
      a2 ^ 3 / (3 * (1 - a2 * u₁ ^ 2)) * u ^ 6 by ring]
  have hcB4_cancel : (a2 ^ 2 / 2 - a4 + cB4) * u ^ 4 = 0 := by
    have h0 : a2 ^ 2 / 2 - a4 + cB4 = 0 := by dsimp [a2, a4, cB4, ω]; ring
    rw [h0, zero_mul]
  dsimp [KB_val]
  linarith

end TaylorCos

end YuQ9.Tails
/-! upstream: YuQ9.Tails.Weven -/
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Tails.Weven`: The 4-Line Exact Even-Degree Spectral Cap `W_even(c)` (Section 5.5)

Formalizes Theorem 5.5 (`thm:weven`) and all three degree-2 spectral rows of Section 5.5 of
`refs/yu_q9_end_to_end_proof.tex` (matching `weven_rhs_arb` in `exact_q9.py`):

1. Even-degree spectral weight `W_even c := ∑_{|S| ≥ 2 even} ĉ(S)²` and even/odd decomposition
   `c = cEven c + cOdd c` with `E[(cEven c)²] = W_even c` (when `E[c] = 0`) and Parseval cap
   `W_even c ≤ 1 - β - v`.
2. **Step 1 (Pointwise budget):** For `c ∈ {-1, 0, +1}`, `I := (cEven c)²` satisfies
   `0 ≤ I ≤ 1` and `I + |cOdd c| ≤ 1`, giving `E[I |Y|] ≤ E[|Y|] - v`.
3. **Step 2 (Elementary exponential bound):** For all `u ≥ 0`, `1 - exp(-u²/2) ≤ u / 2`, giving
   `W_even c ≤ (E[|Y|] - v) / (2 σ) + E[exp(-Y² / (2 σ²))]`.
4. **Step 3 (Cosine domination & Hubbard–Stratonovich):** `cos x ≤ exp(-x²/2)` on `[-π/2, π/2]`,
   giving `E[exp(-Y² / (2 σ²))] ≤ σ / √(σ² + v) + 2 Φ(-π σ / (2 B))`.
5. **Theorem 5.5 (`weven_cap`)**, box-uniform maximizer of `α_max √v - v` on `[V_lo, V_hi]`, and
   all three pure degree-2 spectral rows (`weven_spectral_row1`, `weven_spectral_row2`,
   `weven_spectral_row3`) valid for all `r ∈ [0, r₀]`.
-/

namespace YuQ9.Tails

open MeasureTheory Set Filter Finset QStab QStab.HC
open scoped Topology

/-! ## 1. Even-Degree Fourier Weight and Even/Odd Decomposition -/

section EvenOdd

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Even-degree Fourier weight `W_even(c) = ∑_{|S| ≥ 2 even} ĉ(S)²`. -/
noncomputable def W_even (c : (ι → Bool) → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => 2 ≤ S.card ∧ Even S.card), fc c S ^ 2

/-- Even part `c^even(z) = (c(z) + c(-z)) / 2`. -/
noncomputable def cEven (c : (ι → Bool) → ℝ) (z : ι → Bool) : ℝ :=
  (c z + c (fun i => !z i)) / 2

/-- Odd part `c^odd(z) = (c(z) - c(-z)) / 2`. -/
noncomputable def cOdd (c : (ι → Bool) → ℝ) (z : ι → Bool) : ℝ :=
  (c z - c (fun i => !z i)) / 2

omit [Fintype ι] [DecidableEq ι] in
lemma chi_neg (S : Finset ι) (z : ι → Bool) :
    chi S (fun i => !z i) = (-1 : ℝ) ^ S.card * chi S z := by
  unfold chi
  have hsgn : ∀ b : Bool, sgn (!b) = (-1 : ℝ) * sgn b := fun b => by cases b <;> simp [sgn]
  simp_rw [hsgn, Finset.prod_mul_distrib, Finset.prod_const]

lemma fc_comp_not (c : (ι → Bool) → ℝ) (S : Finset ι) :
    fc (fun z => c (fun i => !z i)) S = (-1 : ℝ) ^ S.card * fc c S := by
  unfold fc
  have h1 := E_comp_not (fun z : ι → Bool => c (fun i => !z i) * chi S z)
  rw [← h1]
  have hrew : (fun z : ι → Bool => c (fun i => !(!z i)) * chi S (fun i => !z i)) =
      fun z => (-1 : ℝ) ^ S.card * (c z * chi S z) := by
    funext z
    simp only [Bool.not_not, chi_neg]
    ring
  rw [hrew, E_smul]

lemma fc_cEven (c : (ι → Bool) → ℝ) (S : Finset ι) :
    fc (cEven c) S = if Even S.card then fc c S else 0 := by
  change E (fun z => (c z + c (fun i => !z i)) / 2 * chi S z) = _
  have hrew : (fun z : ι → Bool => (c z + c (fun i => !z i)) / 2 * chi S z) =
      fun z => (1 / 2 : ℝ) * (c z * chi S z + c (fun i => !z i) * chi S z) :=
    funext fun z => by ring
  rw [hrew, E_smul, E_add]
  change (1 / 2 : ℝ) * (fc c S + fc (fun z => c (fun i => !z i)) S) = _
  rw [fc_comp_not]
  by_cases he : Even S.card
  · rw [if_pos he, he.neg_one_pow]; ring
  · rw [if_neg he, (Nat.not_even_iff_odd.mp he).neg_one_pow]; ring

lemma fc_cOdd (c : (ι → Bool) → ℝ) (S : Finset ι) :
    fc (cOdd c) S = if Odd S.card then fc c S else 0 := by
  change E (fun z => (c z - c (fun i => !z i)) / 2 * chi S z) = _
  have hrew : (fun z : ι → Bool => (c z - c (fun i => !z i)) / 2 * chi S z) =
      fun z => (1 / 2 : ℝ) * (c z * chi S z + (-1 : ℝ) * (c (fun i => !z i) * chi S z)) :=
    funext fun z => by ring
  rw [hrew, E_smul, E_add, E_smul]
  change (1 / 2 : ℝ) * (fc c S + (-1 : ℝ) * fc (fun z => c (fun i => !z i)) S) = _
  rw [fc_comp_not]
  by_cases ho : Odd S.card
  · rw [if_pos ho, ho.neg_one_pow]; ring
  · have he : Even S.card := Nat.not_odd_iff_even.mp ho
    rw [if_neg ho, he.neg_one_pow]; ring

/-- When `E[c] = 0`, `E[(c^even)²] = W_even(c)`. -/
theorem E_cEven_sq_eq_W_even {c : (ι → Bool) → ℝ} (hbal : E c = 0) :
    E (fun z => cEven c z ^ 2) = W_even c := by
  have hsq : (fun z => cEven c z ^ 2) = fun z => cEven c z * cEven c z := funext fun z => sq _
  rw [hsq, plancherel]
  unfold W_even
  have hfc0 : fc c ∅ = 0 := by rw [fc_empty]; exact hbal
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fc_cEven]
  by_cases he : Even S.card
  · rw [if_pos he]
    by_cases h2 : 2 ≤ S.card
    · rw [if_pos ⟨h2, he⟩]; ring
    · rw [if_neg (fun h => h2 h.1)]
      have hc0 : S.card = 0 := by
        obtain ⟨k, hk⟩ := he; omega
      rw [Finset.card_eq_zero.mp hc0, hfc0]; ring
  · rw [if_neg he, if_neg (fun h => he h.2)]; ring

/-- Trivial Parseval cap: `W_even(c) ≤ 1 - β - v` whenever `E[c] = 0`, `E[c²] = 1 - β`,
and `v = ∑ ĉ({i})²`. -/
theorem W_even_le_parseval {c : (ι → Bool) → ℝ} {β : ℝ}
    (_hbal : E c = 0) (hc2 : E (fun z => c z ^ 2) = 1 - β) :
    W_even c ≤ 1 - β - pow_sum (fun i => fc c {i}) 2 := by
  have hpars : ∑ S : Finset ι, fc c S ^ 2 = 1 - β := by
    have h := plancherel c c
    have hsq : (fun z => c z * c z) = fun z => c z ^ 2 := funext fun z => (sq _).symm
    rw [hsq, hc2] at h
    have hsum : ∑ S : Finset ι, fc c S * fc c S = ∑ S : Finset ι, fc c S ^ 2 :=
      Finset.sum_congr rfl fun S _ => (sq _).symm
    linarith
  set Ev : Finset (Finset ι) := (Finset.univ : Finset (Finset ι)).filter (fun S => 2 ≤ S.card ∧ Even S.card)
  set One : Finset (Finset ι) := (Finset.univ : Finset ι).powersetCard 1
  have hdisj : Disjoint Ev One := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    simp only [Ev, Finset.mem_filter, Finset.mem_univ, true_and] at hS1
    simp only [One, Finset.mem_powersetCard] at hS2
    omega
  have hW1 : pow_sum (fun i => fc c {i}) 2 = ∑ S ∈ One, fc c S ^ 2 := by
    unfold pow_sum; simp [One, Finset.powersetCard_one]
  have hle : ∑ S ∈ Ev ∪ One, fc c S ^ 2 ≤ ∑ S : Finset ι, fc c S ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  rw [Finset.sum_union hdisj, ← hW1, hpars] at hle
  unfold W_even
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Step 1 of Theorem 5.5: pointwise budget `I + |c^odd| ≤ 1` for `c ∈ {-1, 0, +1}`. -/
lemma cEven_sq_add_abs_cOdd_le_one {c : (ι → Bool) → ℝ}
    (hc : ∀ z, c z = -1 ∨ c z = 0 ∨ c z = 1) (z : ι → Bool) :
    cEven c z ^ 2 + |cOdd c z| ≤ 1 ∧ 0 ≤ cEven c z ^ 2 ∧ cEven c z ^ 2 ≤ 1 := by
  unfold cEven cOdd
  rcases hc z with h1 | h1 | h1 <;> rcases hc (fun i => !z i) with h2 | h2 | h2 <;>
    rw [h1, h2] <;> norm_num

/-- `E[c^odd · Y] = v = ∑ ĉ({i})²` for `Y = radSum (fun i => fc c {i})`. -/
lemma E_cOdd_mul_Y (c : (ι → Bool) → ℝ) :
    E (fun z => cOdd c z * radSum (fun i => fc c {i}) z) = pow_sum (fun i => fc c {i}) 2 := by
  unfold radSum pow_sum
  have hrew : (fun z : ι → Bool => cOdd c z * ∑ i, fc c {i} * sgn (z i)) =
      fun z => ∑ i : ι, fc c {i} * (cOdd c z * chi {i} z) := by
    funext z; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [chi_singleton]; ring
  rw [hrew, E_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [E_smul]
  change fc c {i} * fc (cOdd c) {i} = fc c {i} ^ 2
  rw [fc_cOdd, Finset.card_singleton, if_pos odd_one]; ring

/-- Step 1 expectation consequence: `E[(c^even)² |Y|] ≤ E[|Y|] - v`. -/
theorem E_cEven_sq_mul_abs_Y_le {c : (ι → Bool) → ℝ}
    (hc : ∀ z, c z = -1 ∨ c z = 0 ∨ c z = 1) :
    let Y := radSum (fun i => fc c {i})
    let v := pow_sum (fun i => fc c {i}) 2
    E (fun z => cEven c z ^ 2 * |Y z|) ≤ E (fun z => |Y z|) - v := by
  intro Y v
  have hv : v = E (fun z => cOdd c z * Y z) := (E_cOdd_mul_Y c).symm
  have h1 : E (fun z => cOdd c z * Y z) ≤ E (fun z => |cOdd c z| * |Y z|) :=
    E_mono fun z => by rw [← abs_mul]; exact le_abs_self _
  have h2 : E (fun z => |cOdd c z| * |Y z|) ≤ E (fun z => (1 - cEven c z ^ 2) * |Y z|) :=
    E_mono fun z => mul_le_mul_of_nonneg_right (by linarith [(cEven_sq_add_abs_cOdd_le_one hc z).1])
      (abs_nonneg _)
  have h3 : E (fun z => (1 - cEven c z ^ 2) * |Y z|) =
      E (fun z => |Y z|) - E (fun z => cEven c z ^ 2 * |Y z|) := by
    have hrew : (fun z => (1 - cEven c z ^ 2) * |Y z|) =
        fun z => |Y z| + (-1 : ℝ) * (cEven c z ^ 2 * |Y z|) := funext fun z => by ring
    rw [hrew, E_add, E_smul]; ring
  linarith

end EvenOdd

/-! ## 2. Elementary Inequalities: `1 - e^{-u²/2} ≤ u/2` and `cos x ≤ e^{-x²/2}` -/

/-- Step 2 elementary inequality: for every `u ≥ 0`, `1 - exp(-u²/2) ≤ u / 2`. -/
theorem one_sub_exp_neg_half_sq_le {u : ℝ} (hu : 0 ≤ u) :
    1 - Real.exp (-(u ^ 2) / 2) ≤ u / 2 := by
  -- Case 1: `u ≥ 2`.
  rcases le_or_gt 2 u with hu2 | hu2
  · have : 0 < Real.exp (-(u ^ 2) / 2) := Real.exp_pos _
    linarith
  -- Case 2: `0 ≤ u ≤ 1`.
  rcases le_or_gt u 1 with hu1 | hu1
  · have hexp := Real.add_one_le_exp (-(u ^ 2) / 2)
    nlinarith
  -- Case 3: `1 < u < 2`: analyze `h(t) = t / 2 - 1 + exp(-t²/2)` via monotonicity of `h'`.
  let h : ℝ → ℝ := fun t => t / 2 - 1 + Real.exp (-(t ^ 2) / 2)
  let h' : ℝ → ℝ := fun t => 1 / 2 - t * Real.exp (-(t ^ 2) / 2)
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t => by
    dsimp [h, h']
    have hlin : HasDerivAt (fun x : ℝ => x / 2 - 1) (1 / 2) t :=
      (((hasDerivAt_id t).div_const 2).sub (hasDerivAt_const t 1)).congr_deriv (by ring)
    have hsq : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-t) t := by
      have := ((hasDerivAt_pow 2 t).neg).div_const 2
      exact this.congr_deriv (by simp; ring)
    have hexp := (Real.hasDerivAt_exp (-(t ^ 2) / 2)).comp t hsq
    exact (hlin.add hexp).congr_deriv (by ring)
  have hh'_deriv : ∀ t : ℝ, HasDerivAt h' ((t ^ 2 - 1) * Real.exp (-(t ^ 2) / 2)) t := fun t => by
    dsimp [h']
    have hsq : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-t) t := by
      have := ((hasDerivAt_pow 2 t).neg).div_const 2
      exact this.congr_deriv (by simp; ring)
    have hexp := (Real.hasDerivAt_exp (-(t ^ 2) / 2)).comp t hsq
    have hprod := (hasDerivAt_id t).mul hexp
    exact ((hasDerivAt_const t (1 / 2 : ℝ)).sub hprod).congr_deriv (by
      dsimp only [Function.comp_apply, id_eq]; ring)
  have hh'_mono : MonotoneOn h' (Icc (1 : ℝ) 2) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 1 2)
      (continuous_iff_continuousAt.mpr fun t => (hh'_deriv t).continuousAt).continuousOn
      (fun t _ => (hh'_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hh'_deriv t).deriv]
        exact mul_nonneg (by nlinarith [ht.1]) (Real.exp_pos _).le)
  have hh1 : 0 ≤ h 1 := by
    dsimp [h]; have := Real.add_one_le_exp (-(1 : ℝ) ^ 2 / 2); norm_num at this ⊢; linarith
  have hh2 : 0 ≤ h 2 := by
    dsimp [h]; have := Real.exp_pos (-(2 : ℝ) ^ 2 / 2); linarith
  suffices 0 ≤ h u by dsimp [h] at this; linarith
  by_cases hsign1 : 0 ≤ h' 1
  · have hmono : MonotoneOn h (Icc (1 : ℝ) 2) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 1 2)
        (continuous_iff_continuousAt.mpr fun t => (hh_deriv t).continuousAt).continuousOn
        (fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hh_deriv t).deriv]
          exact hsign1.trans (hh'_mono ⟨le_rfl, by norm_num⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le))
    exact hh1.trans (hmono ⟨le_rfl, by norm_num⟩ ⟨hu1.le, hu2.le⟩ hu1.le)
  · by_cases hsign2 : h' 2 ≤ 0
    · have hanti : AntitoneOn h (Icc (1 : ℝ) 2) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 1 2)
          (continuous_iff_continuousAt.mpr fun t => (hh_deriv t).continuousAt).continuousOn
          (fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            rw [(hh_deriv t).deriv]
            exact (hh'_mono ⟨ht.1.le, ht.2.le⟩ ⟨by norm_num, le_rfl⟩ ht.2.le).trans hsign2)
      exact hh2.trans (hanti ⟨hu1.le, hu2.le⟩ ⟨by norm_num, le_rfl⟩ hu2.le)
    · -- `h'(1) < 0 < h'(2)`: IVT yields `u_* ∈ [1, 2]` with `h'(u_*) = 0`, minimizing `h` on `[1, 2]`.
      have hlt1 : h' 1 < 0 := lt_of_not_ge hsign1
      have hgt2 : 0 < h' 2 := lt_of_not_ge hsign2
      have hcont' : ContinuousOn h' (Icc (1 : ℝ) 2) :=
        (continuous_iff_continuousAt.mpr fun t => (hh'_deriv t).continuousAt).continuousOn
      obtain ⟨us, hus_mem, hus_zero⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont'
        ⟨hlt1.le, hgt2.le⟩
      have hus_pos : 0 < us := by linarith [hus_mem.1]
      have hhus_nn : 0 ≤ h us := by
        have hexp_eq : Real.exp (-(us ^ 2) / 2) = 1 / (2 * us) := by
          dsimp [h'] at hus_zero
          have hmul : us * Real.exp (-(us ^ 2) / 2) = 1 / 2 := by linarith
          calc Real.exp (-(us ^ 2) / 2) = (us * Real.exp (-(us ^ 2) / 2)) / us := by
                field_simp [hus_pos.ne']
            _ = (1 / 2) / us := by rw [hmul]
            _ = 1 / (2 * us) := by ring
        have hval : h us = (us - 1) ^ 2 / (2 * us) := by
          dsimp [h]; rw [hexp_eq]; field_simp [hus_pos.ne']; ring
        rw [hval]; positivity
      rcases le_total u us with hle | hge
      · have hanti : AntitoneOn h (Icc (1 : ℝ) us) :=
          antitoneOn_of_deriv_nonpos (convex_Icc 1 us)
            (continuous_iff_continuousAt.mpr fun t => (hh_deriv t).continuousAt).continuousOn
            (fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              rw [interior_Icc] at ht
              rw [(hh_deriv t).deriv, ← hus_zero]
              exact hh'_mono ⟨ht.1.le, ht.2.le.trans hus_mem.2⟩ hus_mem ht.2.le)
        exact hhus_nn.trans (hanti ⟨hu1.le, hle⟩ ⟨hus_mem.1, le_rfl⟩ hle)
      · have hmono : MonotoneOn h (Icc us (2 : ℝ)) :=
          monotoneOn_of_deriv_nonneg (convex_Icc us 2)
            (continuous_iff_continuousAt.mpr fun t => (hh_deriv t).continuousAt).continuousOn
            (fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              rw [interior_Icc] at ht
              rw [(hh_deriv t).deriv, ← hus_zero]
              exact hh'_mono hus_mem ⟨hus_mem.1.trans ht.1.le, ht.2.le⟩ ht.1.le)
        exact hhus_nn.trans (hmono ⟨le_rfl, hus_mem.2⟩ ⟨hge, hu2.le⟩ hge)

/-- Step 3 elementary inequality: `cos x ≤ exp(-x²/2)` for all `x ∈ [-π/2, π/2]`. -/
theorem cos_le_exp_neg_half_sq {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    Real.cos x ≤ Real.exp (-(x ^ 2) / 2) := by
  suffices hnn : ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi / 2 → Real.cos t ≤ Real.exp (-(t ^ 2) / 2) by
    rcases le_total 0 x with h | h
    · exact hnn x h (by rwa [abs_of_nonneg h] at hx)
    · rw [← Real.cos_neg, ← neg_sq x]
      exact hnn (-x) (by linarith) (by rwa [abs_of_nonpos h] at hx)
  intro t ht0 htpi
  -- First show `q(s) = sin s - s * cos s ≥ 0` on `[0, π/2]`.
  let q : ℝ → ℝ := fun s => Real.sin s - s * Real.cos s
  have hq_deriv : ∀ s : ℝ, HasDerivAt q (s * Real.sin s) s := fun s => by
    dsimp [q]
    have h1 := Real.hasDerivAt_sin s
    have h2 := (hasDerivAt_id s).mul (Real.hasDerivAt_cos s)
    exact (h1.sub h2).congr_deriv (by dsimp only [id_eq]; ring)
  have hq_mono : MonotoneOn q (Icc (0 : ℝ) (Real.pi / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (continuous_iff_continuousAt.mpr fun s => (hq_deriv s).continuousAt).continuousOn
      (fun s _ => (hq_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        rw [(hq_deriv s).deriv]
        exact mul_nonneg hs.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le (by linarith [hs.2, Real.pi_pos])))
  -- Hence `f(s) = cos s * exp(s²/2)` is antitone on `[0, π/2]` with `f(0) = 1`.
  let f : ℝ → ℝ := fun s => Real.cos s * Real.exp (s ^ 2 / 2)
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (-q s * Real.exp (s ^ 2 / 2)) s := fun s => by
    dsimp [f, q]
    have hsq : HasDerivAt (fun z : ℝ => z ^ 2 / 2) s s := by
      exact ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by simp)
    have hexp := (Real.hasDerivAt_exp (s ^ 2 / 2)).comp s hsq
    exact ((Real.hasDerivAt_cos s).mul hexp).congr_deriv (by
      dsimp only [Function.comp_apply]; ring)
  have hf_anti : AntitoneOn f (Icc (0 : ℝ) (Real.pi / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
      (continuous_iff_continuousAt.mpr fun s => (hf_deriv s).continuousAt).continuousOn
      (fun s _ => (hf_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        rw [(hf_deriv s).deriv]
        have hqs : 0 ≤ q s := by
          have h0 : q 0 = 0 := by simp [q]
          rw [← h0]; exact hq_mono ⟨le_rfl, by positivity⟩ ⟨hs.1.le, hs.2.le⟩ hs.1.le
        have hexp := (Real.exp_pos (s ^ 2 / 2)).le
        nlinarith)
  have hft : f t ≤ f 0 := hf_anti ⟨le_rfl, by positivity⟩ ⟨ht0, htpi⟩ ht0
  have hf0 : f 0 = 1 := by simp [f]
  rw [hf0] at hft
  dsimp [f] at hft
  have hpos := Real.exp_pos (-(t ^ 2) / 2)
  have hmul := mul_le_mul_of_nonneg_right hft hpos.le
  rw [mul_assoc, ← Real.exp_add, show t ^ 2 / 2 + -(t ^ 2) / 2 = 0 by ring, Real.exp_zero,
    mul_one, one_mul] at hmul
  exact hmul

/-- **Hubbard–Stratonovich Gaussian Upper Bound (reused in `Weven` and `LowBeta`):**
For any `a : ι → ℝ` with `v = pow_sum a 2`, `∀ i, |a i| ≤ B`, `B > 0`, and `σ > 0`:
`E[exp(-Y² / (2 σ²))] ≤ σ / √(σ² + v) + 2 Φ(-π σ / (2 B))`. -/
theorem E_exp_neg_div_two_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {B σ : ℝ} (hB : 0 < B) (hσ : 0 < σ) (ha_le : ∀ i, |a i| ≤ B) :
    E (fun z => Real.exp (-(radSum a z ^ 2) / (2 * σ ^ 2))) ≤
      σ / Real.sqrt (σ ^ 2 + pow_sum a 2) + 2 * stdNormalTail (Real.pi * σ / (2 * B)) := by
  have hg : 0 ≤ 1 / (2 * σ ^ 2) := by positivity
  have hrew : (fun z : ι → Bool => Real.exp (-(radSum a z ^ 2) / (2 * σ ^ 2))) =
      fun z => Real.exp (-((1 / (2 * σ ^ 2)) * radSum a z ^ 2)) :=
    funext fun z => by congr 1; ring
  rw [hrew, hubbard_stratonovich_radSum a hg]
  have hsqrt_g : Real.sqrt (2 * (1 / (2 * σ ^ 2))) = 1 / σ := by
    have : 2 * (1 / (2 * σ ^ 2)) = (1 / σ) ^ 2 := by field_simp [hσ.ne']
    rw [this, Real.sqrt_sq (by positivity)]
  simp_rw [hsqrt_g]
  set M : ℝ := Real.pi * σ / (2 * B)
  have hM : 0 ≤ M := by positivity
  -- Pointwise bound in `z`: `∏ cos(a_i z / σ) ≤ exp(-v z² / (2 σ²)) + 1_{|z| > M}`.
  have hpt : ∀ z : ℝ,
      (∏ i : ι, Real.cos (1 / σ * a i * z)) * stdNormalPdf z ≤
        (Real.exp (-((pow_sum a 2 / (2 * σ ^ 2)) * z ^ 2)) +
         Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z) * stdNormalPdf z := by
    intro z
    apply mul_le_mul_of_nonneg_right _ (stdNormalPdf_nonneg z)
    by_cases hz : M < |z|
    · have hind : Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z = 1 :=
        Set.indicator_of_mem (show z ∈ {z : ℝ | M < |z|} from hz) _
      rw [hind]
      have hprod_le1 : ∏ i : ι, Real.cos (1 / σ * a i * z) ≤ 1 := by
        calc ∏ i : ι, Real.cos (1 / σ * a i * z)
            ≤ |∏ i : ι, Real.cos (1 / σ * a i * z)| := le_abs_self _
          _ = ∏ i : ι, |Real.cos (1 / σ * a i * z)| := Finset.abs_prod _ _
          _ ≤ ∏ _i : ι, (1 : ℝ) := Finset.prod_le_prod (fun i _ => abs_nonneg _)
                (fun i _ => Real.abs_cos_le_one _)
          _ = 1 := Finset.prod_const_one
      linarith [Real.exp_pos (-((pow_sum a 2 / (2 * σ ^ 2)) * z ^ 2))]
    · push Not at hz
      have hind : Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z = 0 :=
        Set.indicator_of_notMem (show z ∉ {z : ℝ | M < |z|} from not_lt.mpr hz) _
      rw [hind, add_zero]
      have harg : ∀ i : ι, |1 / σ * a i * z| ≤ Real.pi / 2 := by
        intro i
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / σ)]
        calc 1 / σ * |a i| * |z| ≤ 1 / σ * B * M := by
              have h1 : 1 / σ * |a i| ≤ 1 / σ * B := mul_le_mul_of_nonneg_left (ha_le i) (by positivity)
              exact mul_le_mul h1 hz (abs_nonneg z) (by positivity)
          _ = Real.pi / 2 := by dsimp [M]; field_simp [hσ.ne', hB.ne']
      have hcos_nn : ∀ i : ι, 0 ≤ Real.cos (1 / σ * a i * z) := fun i =>
        Real.cos_nonneg_of_mem_Icc (abs_le.mp (harg i))
      have hprod : ∏ i : ι, Real.cos (1 / σ * a i * z) ≤
          ∏ i : ι, Real.exp (-((1 / σ * a i * z) ^ 2) / 2) :=
        Finset.prod_le_prod (fun i _ => hcos_nn i) (fun i _ => cos_le_exp_neg_half_sq (harg i))
      refine hprod.trans (le_of_eq ?_)
      rw [← Real.exp_sum]
      congr 1
      unfold pow_sum
      rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by field_simp [hσ.ne']
  have hint_lhs : Integrable (fun z : ℝ => (∏ i : ι, Real.cos (1 / σ * a i * z)) * stdNormalPdf z) := by
    refine integrable_stdNormalPdf.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPdf_pos z)]
    apply mul_le_of_le_one_left (stdNormalPdf_nonneg z)
    rw [Finset.abs_prod]
    calc ∏ i : ι, |Real.cos (1 / σ * a i * z)| ≤ ∏ _i : ι, (1 : ℝ) :=
          Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => Real.abs_cos_le_one _)
      _ = 1 := Finset.prod_const_one
  have hint_exp : Integrable (fun z : ℝ =>
      Real.exp (-((pow_sum a 2 / (2 * σ ^ 2)) * z ^ 2)) * stdNormalPdf z) := by
    refine integrable_stdNormalPdf.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (stdNormalPdf_pos z)]
    have hnn : 0 ≤ (pow_sum a 2 / (2 * σ ^ 2)) * z ^ 2 :=
      mul_nonneg (div_nonneg (pow_sum_two_nonneg a) (by positivity)) (sq_nonneg z)
    exact mul_le_of_le_one_left (stdNormalPdf_nonneg z) (Real.exp_le_one_iff.mpr (by linarith))
  have hint_ind : Integrable (fun z : ℝ =>
      Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z * stdNormalPdf z) := by
    have hset : {z : ℝ | M < |z|} = Iio (-M) ∪ Ioi M := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
      constructor
      · rintro (h | h)
        · exact Or.inr h
        · exact Or.inl (by linarith)
      · rintro (h | h)
        · exact Or.inr (by linarith)
        · exact Or.inl h
    have hmeas : MeasurableSet {z : ℝ | M < |z|} := by
      rw [hset]; exact measurableSet_Iio.union measurableSet_Ioi
    have hrew_ind : (fun z : ℝ => Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z * stdNormalPdf z) =
        Set.indicator {z : ℝ | M < |z|} stdNormalPdf := by
      funext z; by_cases hz : z ∈ {z : ℝ | M < |z|} <;> simp [hz]
    rw [hrew_ind]
    exact integrable_stdNormalPdf.indicator hmeas
  have hint_rhs : Integrable (fun z : ℝ =>
      (Real.exp (-((pow_sum a 2 / (2 * σ ^ 2)) * z ^ 2)) +
       Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z) * stdNormalPdf z) :=
    (hint_exp.add hint_ind).congr (Eventually.of_forall fun z => by dsimp only [Pi.add_apply]; ring)
  calc ∫ z : ℝ, (∏ i : ι, Real.cos (1 / σ * a i * z)) * stdNormalPdf z
      ≤ ∫ z : ℝ, (Real.exp (-((pow_sum a 2 / (2 * σ ^ 2)) * z ^ 2)) +
          Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z) * stdNormalPdf z :=
        integral_mono hint_lhs hint_rhs hpt
    _ = (∫ z : ℝ, Real.exp (-((pow_sum a 2 / (2 * σ ^ 2)) * z ^ 2)) * stdNormalPdf z) +
        (∫ z : ℝ, Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z * stdNormalPdf z) := by
        rw [← integral_add hint_exp hint_ind]; congr 1; funext z; ring
    _ = 1 / Real.sqrt (1 + 2 * (pow_sum a 2 / (2 * σ ^ 2))) + 2 * stdNormalTail M := by
        rw [integral_exp_neg_mul_sq_mul_stdNormalPdf (div_nonneg (pow_sum_two_nonneg a) (by positivity)),
          integral_indicator_abs_gt_stdNormalPdf hM]
    _ = σ / Real.sqrt (σ ^ 2 + pow_sum a 2) + 2 * stdNormalTail M := by
        congr 1
        have hv_nn : 0 ≤ pow_sum a 2 := pow_sum_two_nonneg a
        have harg : 1 + 2 * (pow_sum a 2 / (2 * σ ^ 2)) = (σ ^ 2 + pow_sum a 2) / σ ^ 2 := by
          field_simp [hσ.ne']
        rw [harg, Real.sqrt_div (by positivity), Real.sqrt_sq hσ.le]
        have hs : Real.sqrt (σ ^ 2 + pow_sum a 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hσ.ne', hs]

/-! ## 3. Theorem 5.5 (`weven_cap`) and Box-Uniform Maximizer -/

/-- **Theorem 5.5 (Even-Degree Spectral Cap, Section 5.5):**
For `c : (ι → Bool) → ℝ` taking values in `{-1, 0, +1}` with `E[c] = 0`, linear part
`Y = ∑ ĉ({i}) z_i`, `v = ∑ ĉ({i})²`, `∀ i, |ĉ({i})| ≤ B` (`B > 0`), and any `σ > 0`:
`W_even(c) ≤ (E[|Y|] - v) / (2 σ) + σ / √(σ² + v) + 2 Φ(-π σ / (2 B))`. -/
theorem weven_cap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : (ι → Bool) → ℝ} (hc : ∀ z, c z = -1 ∨ c z = 0 ∨ c z = 1) (hbal : E c = 0)
    {B σ : ℝ} (hB : 0 < B) (hσ : 0 < σ) (hfc_le : ∀ i, |fc c {i}| ≤ B) :
    let Y := radSum (fun i => fc c {i})
    let v := pow_sum (fun i => fc c {i}) 2
    W_even c ≤ (E (fun z => |Y z|) - v) / (2 * σ) +
      σ / Real.sqrt (σ ^ 2 + v) + 2 * stdNormalTail (Real.pi * σ / (2 * B)) := by
  intro Y v
  rw [← E_cEven_sq_eq_W_even hbal]
  -- Pointwise: `I ≤ I * |Y| / (2 σ) + exp(-Y² / (2 σ²))`.
  have hpt : ∀ z : ι → Bool,
      cEven c z ^ 2 ≤ cEven c z ^ 2 * |Y z| / (2 * σ) + Real.exp (-(Y z ^ 2) / (2 * σ ^ 2)) := by
    intro z
    have hI := cEven_sq_add_abs_cOdd_le_one hc z
    have hexp := one_sub_exp_neg_half_sq_le (u := |Y z| / σ) (div_nonneg (abs_nonneg _) hσ.le)
    have harg : -((|Y z| / σ) ^ 2) / 2 = -(Y z ^ 2) / (2 * σ ^ 2) := by
      rw [div_pow, sq_abs]; field_simp [hσ.ne']
    rw [harg] at hexp
    have hmul : cEven c z ^ 2 * (1 - Real.exp (-(Y z ^ 2) / (2 * σ ^ 2))) ≤
        cEven c z ^ 2 * (|Y z| / σ / 2) :=
      mul_le_mul_of_nonneg_left hexp hI.2.1
    have h2 : cEven c z ^ 2 * Real.exp (-(Y z ^ 2) / (2 * σ ^ 2)) ≤
        1 * Real.exp (-(Y z ^ 2) / (2 * σ ^ 2)) :=
      mul_le_mul_of_nonneg_right hI.2.2 (Real.exp_pos _).le
    have hlin : cEven c z ^ 2 * (|Y z| / σ / 2) = cEven c z ^ 2 * |Y z| / (2 * σ) := by ring
    linarith
  have hE1 : E (fun z => cEven c z ^ 2) ≤
      E (fun z => cEven c z ^ 2 * |Y z|) / (2 * σ) +
      E (fun z => Real.exp (-(Y z ^ 2) / (2 * σ ^ 2))) := by
    calc E (fun z => cEven c z ^ 2)
        ≤ E (fun z => cEven c z ^ 2 * |Y z| / (2 * σ) + Real.exp (-(Y z ^ 2) / (2 * σ ^ 2))) :=
          E_mono hpt
      _ = E (fun z => (1 / (2 * σ)) * (cEven c z ^ 2 * |Y z|)) +
          E (fun z => Real.exp (-(Y z ^ 2) / (2 * σ ^ 2))) := by
          rw [E_add]; congr 2; funext z; ring
      _ = E (fun z => cEven c z ^ 2 * |Y z|) / (2 * σ) +
          E (fun z => Real.exp (-(Y z ^ 2) / (2 * σ ^ 2))) := by
          rw [E_smul]; ring
  have hstep1 := div_le_div_of_nonneg_right (E_cEven_sq_mul_abs_Y_le hc) (by positivity : 0 ≤ 2 * σ)
  have hstep3 := E_exp_neg_div_two_sq_le (fun i => fc c {i}) hB hσ hfc_le
  linarith

/-- Box-uniform maximizer of `α √v - v` on `v ∈ [V_lo, V_hi]` (matching `weven_rhs_arb` in `exact_q9.py`). -/
theorem alpha_sqrt_sub_self_le {α V_lo V_hi v : ℝ}
    (hα : 0 ≤ α) (hVlo : 0 ≤ V_lo) (hvlo : V_lo ≤ v) (hvhi : v ≤ V_hi) :
    α * Real.sqrt v - v ≤
      if α ^ 2 / 4 ≤ V_lo then α * Real.sqrt V_lo - V_lo
      else if V_hi ≤ α ^ 2 / 4 then α * Real.sqrt V_hi - V_hi
      else α ^ 2 / 4 := by
  have hv0 : 0 ≤ v := hVlo.trans hvlo
  have hsq_v : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv0
  have hsq_lo : Real.sqrt V_lo ^ 2 = V_lo := Real.sq_sqrt hVlo
  have hsq_hi : Real.sqrt V_hi ^ 2 = V_hi := Real.sq_sqrt (hv0.trans hvhi)
  split_ifs with h1 h2
  · have hsv : α / 2 ≤ Real.sqrt V_lo := by
      have h := Real.sqrt_le_sqrt h1
      rwa [show α ^ 2 / 4 = (α / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)] at h
    have hle : Real.sqrt V_lo ≤ Real.sqrt v := Real.sqrt_le_sqrt hvlo
    nlinarith [Real.sqrt_nonneg V_lo, Real.sqrt_nonneg v]
  · have hsv : Real.sqrt V_hi ≤ α / 2 := by
      have h := Real.sqrt_le_sqrt h2
      rwa [show α ^ 2 / 4 = (α / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)] at h
    have hle : Real.sqrt v ≤ Real.sqrt V_hi := Real.sqrt_le_sqrt hvhi
    nlinarith [Real.sqrt_nonneg V_hi, Real.sqrt_nonneg v]
  · nlinarith [sq_nonneg (Real.sqrt v - α / 2)]

/-! ## 4. Three Pure Degree-2 Spectral Rows (Section 5.5, Lines 2378–2391) -/

section SpectralRows

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma E_a_sq_fourier (r : ℝ) (c : (ι → Bool) → ℝ) :
    E (fun z => T r c z ^ 2) = ∑ S : Finset ι, r ^ (2 * S.card) * fc c S ^ 2 := by
  have hsq : (fun z => T r c z ^ 2) = fun z => T r c z * T r c z := funext fun z => sq _
  rw [hsq, plancherel]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fc_T, show 2 * S.card = S.card + S.card by omega, pow_add]; ring

private lemma E_c_mul_a_fourier (r : ℝ) (c : (ι → Bool) → ℝ) :
    E (fun z => c z * T r c z) = ∑ S : Finset ι, r ^ S.card * fc c S ^ 2 := by
  rw [plancherel]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fc_T]; ring

private lemma E_Y_sq_eq_sum_card1 (c : (ι → Bool) → ℝ) :
    E (fun z => radSum (fun i => fc c {i}) z ^ 2) =
      ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = 1), fc c S ^ 2 := by
  rw [E_radSum_pow_two]
  unfold pow_sum
  have hfilt : (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = 1) =
      (Finset.univ : Finset ι).image (fun i => ({i} : Finset ι)) := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.card_eq_one]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
  rw [hfilt, Finset.sum_image (fun i _ j _ hij => Finset.singleton_injective hij)]

/-- **Weven Spectral Row 1 (Section 5.5):**
For `0 ≤ r ≤ r₀ ≤ 1`, `c² + d = 1`, `E[c] = 0`, `a = T_r c`, `Y = radSum (ĉ({·}))`,
and `W_even c ≤ W_ev`:
`E[a² + r₀⁶ d - (r₀² - r₀⁶) Y²] ≤ r₀⁶ + (r₀⁴ - r₀⁶) W_ev`. -/
theorem weven_spectral_row1 {r r₀ W_ev : ℝ} (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) (hr₀1 : r₀ ≤ 1)
    {c d : (ι → Bool) → ℝ} (hcd : ∀ z, c z ^ 2 + d z = 1) (hbal : E c = 0)
    (hWev : W_even c ≤ W_ev) :
    let a := T r c
    let Y := radSum (fun i => fc c {i})
    E (fun z => a z ^ 2 + r₀ ^ 6 * d z - (r₀ ^ 2 - r₀ ^ 6) * Y z ^ 2) ≤
      r₀ ^ 6 + (r₀ ^ 4 - r₀ ^ 6) * W_ev := by
  intro a Y
  have hfc0 : fc c ∅ = 0 := by rw [fc_empty]; exact hbal
  have hr₀0 : 0 ≤ r₀ := hr0.trans hrr₀
  have hEd : E d = 1 - ∑ S : Finset ι, fc c S ^ 2 := by
    have h1 : d = fun z => 1 + (-1 : ℝ) * (c z * c z) := funext fun z => by
      have := hcd z; rw [sq] at this; linarith
    rw [h1, E_add, E_smul, E_const, plancherel]
    have hsq : ∑ S : Finset ι, fc c S * fc c S = ∑ S : Finset ι, fc c S ^ 2 :=
      Finset.sum_congr rfl fun S _ => (sq _).symm
    linarith
  have hlhs : E (fun z => a z ^ 2 + r₀ ^ 6 * d z - (r₀ ^ 2 - r₀ ^ 6) * Y z ^ 2) =
      r₀ ^ 6 + (∑ S : Finset ι, (r ^ (2 * S.card) - r₀ ^ 6) * fc c S ^ 2) -
      (r₀ ^ 2 - r₀ ^ 6) * ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = 1), fc c S ^ 2 := by
    have hrew : (fun z => a z ^ 2 + r₀ ^ 6 * d z - (r₀ ^ 2 - r₀ ^ 6) * Y z ^ 2) =
        fun z => (a z ^ 2 + r₀ ^ 6 * d z) + (-(r₀ ^ 2 - r₀ ^ 6)) * Y z ^ 2 := funext fun z => by ring
    rw [hrew, E_add, E_add, E_smul, E_smul, E_a_sq_fourier, hEd, E_Y_sq_eq_sum_card1]
    have hsum : ∑ S : Finset ι, (r ^ (2 * S.card) - r₀ ^ 6) * fc c S ^ 2 =
        (∑ S : Finset ι, r ^ (2 * S.card) * fc c S ^ 2) - r₀ ^ 6 * ∑ S : Finset ι, fc c S ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun S _ => by ring
    linarith
  rw [hlhs]
  have hdiff : (∑ S : Finset ι, (r ^ (2 * S.card) - r₀ ^ 6) * fc c S ^ 2) -
      (r₀ ^ 2 - r₀ ^ 6) * ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = 1), fc c S ^ 2 ≤
      (r₀ ^ 4 - r₀ ^ 6) * W_even c := by
    unfold W_even
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    rcases Nat.eq_zero_or_pos S.card with hc0 | hcpos
    · rw [Finset.card_eq_zero.mp hc0, hfc0]; simp
    · by_cases hc1 : S.card = 1
      · rw [if_pos hc1, if_neg (fun h => by omega)]
        have hle : r ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hr0 hrr₀ 2
        rw [hc1, mul_one]; nlinarith [sq_nonneg (fc c S)]
      · rw [if_neg hc1]
        have hc2 : 2 ≤ S.card := by omega
        by_cases he : Even S.card
        · rw [if_pos ⟨hc2, he⟩]
          have hpow : r ^ (2 * S.card) ≤ r₀ ^ 4 := by
            calc r ^ (2 * S.card) ≤ r₀ ^ (2 * S.card) := pow_le_pow_left₀ hr0 hrr₀ _
              _ ≤ r₀ ^ 4 := pow_le_pow_of_le_one hr₀0 hr₀1 (by omega)
          nlinarith [sq_nonneg (fc c S)]
        · rw [if_neg (fun h => he h.2)]
          have hc3 : 3 ≤ S.card := by
            have ho := Nat.not_even_iff_odd.mp he; obtain ⟨k, hk⟩ := ho; omega
          have hpow : r ^ (2 * S.card) ≤ r₀ ^ 6 := by
            calc r ^ (2 * S.card) ≤ r₀ ^ (2 * S.card) := pow_le_pow_left₀ hr0 hrr₀ _
              _ ≤ r₀ ^ 6 := pow_le_pow_of_le_one hr₀0 hr₀1 (by omega)
          nlinarith [sq_nonneg (fc c S)]
  have hcoef : 0 ≤ r₀ ^ 4 - r₀ ^ 6 := by
    have : r₀ ^ 6 ≤ r₀ ^ 4 := pow_le_pow_of_le_one hr₀0 hr₀1 (by norm_num)
    linarith
  nlinarith

/-- **Weven Spectral Row 2 (Section 5.5):**
`E[c a + r₀³ d - (r₀ - r₀³) Y²] ≤ r₀³ + (r₀² - r₀³) W_ev`. -/
theorem weven_spectral_row2 {r r₀ W_ev : ℝ} (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) (hr₀1 : r₀ ≤ 1)
    {c d : (ι → Bool) → ℝ} (hcd : ∀ z, c z ^ 2 + d z = 1) (hbal : E c = 0)
    (hWev : W_even c ≤ W_ev) :
    let a := T r c
    let Y := radSum (fun i => fc c {i})
    E (fun z => c z * a z + r₀ ^ 3 * d z - (r₀ - r₀ ^ 3) * Y z ^ 2) ≤
      r₀ ^ 3 + (r₀ ^ 2 - r₀ ^ 3) * W_ev := by
  intro a Y
  have hfc0 : fc c ∅ = 0 := by rw [fc_empty]; exact hbal
  have hr₀0 : 0 ≤ r₀ := hr0.trans hrr₀
  have hEd : E d = 1 - ∑ S : Finset ι, fc c S ^ 2 := by
    have h1 : d = fun z => 1 + (-1 : ℝ) * (c z * c z) := funext fun z => by
      have := hcd z; rw [sq] at this; linarith
    rw [h1, E_add, E_smul, E_const, plancherel]
    have hsq : ∑ S : Finset ι, fc c S * fc c S = ∑ S : Finset ι, fc c S ^ 2 :=
      Finset.sum_congr rfl fun S _ => (sq _).symm
    linarith
  have hlhs : E (fun z => c z * a z + r₀ ^ 3 * d z - (r₀ - r₀ ^ 3) * Y z ^ 2) =
      r₀ ^ 3 + (∑ S : Finset ι, (r ^ S.card - r₀ ^ 3) * fc c S ^ 2) -
      (r₀ - r₀ ^ 3) * ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = 1), fc c S ^ 2 := by
    have hrew : (fun z => c z * a z + r₀ ^ 3 * d z - (r₀ - r₀ ^ 3) * Y z ^ 2) =
        fun z => (c z * a z + r₀ ^ 3 * d z) + (-(r₀ - r₀ ^ 3)) * Y z ^ 2 := funext fun z => by ring
    rw [hrew, E_add, E_add, E_smul, E_smul, E_c_mul_a_fourier, hEd, E_Y_sq_eq_sum_card1]
    have hsum : ∑ S : Finset ι, (r ^ S.card - r₀ ^ 3) * fc c S ^ 2 =
        (∑ S : Finset ι, r ^ S.card * fc c S ^ 2) - r₀ ^ 3 * ∑ S : Finset ι, fc c S ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun S _ => by ring
    linarith
  rw [hlhs]
  have hdiff : (∑ S : Finset ι, (r ^ S.card - r₀ ^ 3) * fc c S ^ 2) -
      (r₀ - r₀ ^ 3) * ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = 1), fc c S ^ 2 ≤
      (r₀ ^ 2 - r₀ ^ 3) * W_even c := by
    unfold W_even
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    rcases Nat.eq_zero_or_pos S.card with hc0 | hcpos
    · rw [Finset.card_eq_zero.mp hc0, hfc0]; simp
    · by_cases hc1 : S.card = 1
      · rw [if_pos hc1, if_neg (fun h => by omega), hc1, pow_one]
        nlinarith [sq_nonneg (fc c S)]
      · rw [if_neg hc1]
        have hc2 : 2 ≤ S.card := by omega
        by_cases he : Even S.card
        · rw [if_pos ⟨hc2, he⟩]
          have hpow : r ^ S.card ≤ r₀ ^ 2 := by
            calc r ^ S.card ≤ r₀ ^ S.card := pow_le_pow_left₀ hr0 hrr₀ _
              _ ≤ r₀ ^ 2 := pow_le_pow_of_le_one hr₀0 hr₀1 hc2
          nlinarith [sq_nonneg (fc c S)]
        · rw [if_neg (fun h => he h.2)]
          have hc3 : 3 ≤ S.card := by
            have ho := Nat.not_even_iff_odd.mp he; obtain ⟨k, hk⟩ := ho; omega
          have hpow : r ^ S.card ≤ r₀ ^ 3 := by
            calc r ^ S.card ≤ r₀ ^ S.card := pow_le_pow_left₀ hr0 hrr₀ _
              _ ≤ r₀ ^ 3 := pow_le_pow_of_le_one hr₀0 hr₀1 hc3
          nlinarith [sq_nonneg (fc c S)]
  have hcoef : 0 ≤ r₀ ^ 2 - r₀ ^ 3 := by
    have : r₀ ^ 3 ≤ r₀ ^ 2 := pow_le_pow_of_le_one hr₀0 hr₀1 (by norm_num)
    linarith
  nlinarith

/-- **Weven Spectral Row 3 (Section 5.5):**
`E[a² - r₀³ c a - (r₀² - r₀⁴) Y²] ≤ (r₀⁴ - r₀⁵) W_ev`. -/
theorem weven_spectral_row3 {r r₀ W_ev : ℝ} (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) (hr₀1 : r₀ ≤ 1)
    {c : (ι → Bool) → ℝ} (hbal : E c = 0) (hWev : W_even c ≤ W_ev) :
    let a := T r c
    let Y := radSum (fun i => fc c {i})
    E (fun z => a z ^ 2 - r₀ ^ 3 * (c z * a z) - (r₀ ^ 2 - r₀ ^ 4) * Y z ^ 2) ≤
      (r₀ ^ 4 - r₀ ^ 5) * W_ev := by
  intro a Y
  have hfc0 : fc c ∅ = 0 := by rw [fc_empty]; exact hbal
  have hr₀0 : 0 ≤ r₀ := hr0.trans hrr₀
  have hlhs : E (fun z => a z ^ 2 - r₀ ^ 3 * (c z * a z) - (r₀ ^ 2 - r₀ ^ 4) * Y z ^ 2) =
      (∑ S : Finset ι, r ^ S.card * (r ^ S.card - r₀ ^ 3) * fc c S ^ 2) -
      (r₀ ^ 2 - r₀ ^ 4) * ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = 1), fc c S ^ 2 := by
    have hrew : (fun z => a z ^ 2 - r₀ ^ 3 * (c z * a z) - (r₀ ^ 2 - r₀ ^ 4) * Y z ^ 2) =
        fun z => (a z ^ 2 + (-(r₀ ^ 3)) * (c z * a z)) + (-(r₀ ^ 2 - r₀ ^ 4)) * Y z ^ 2 :=
      funext fun z => by ring
    rw [hrew, E_add, E_add, E_smul, E_smul, E_a_sq_fourier, E_c_mul_a_fourier, E_Y_sq_eq_sum_card1]
    have hsum : ∑ S : Finset ι, r ^ S.card * (r ^ S.card - r₀ ^ 3) * fc c S ^ 2 =
        (∑ S : Finset ι, r ^ (2 * S.card) * fc c S ^ 2) -
        r₀ ^ 3 * ∑ S : Finset ι, r ^ S.card * fc c S ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [show 2 * S.card = S.card + S.card by omega, pow_add]; ring
    linarith
  rw [hlhs]
  have hcoef : 0 ≤ r₀ ^ 4 - r₀ ^ 5 := by
    have : r₀ ^ 5 ≤ r₀ ^ 4 := pow_le_pow_of_le_one hr₀0 hr₀1 (by norm_num)
    linarith
  have hdiff : (∑ S : Finset ι, r ^ S.card * (r ^ S.card - r₀ ^ 3) * fc c S ^ 2) -
      (r₀ ^ 2 - r₀ ^ 4) * ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = 1), fc c S ^ 2 ≤
      (r₀ ^ 4 - r₀ ^ 5) * W_even c := by
    unfold W_even
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    rcases Nat.eq_zero_or_pos S.card with hc0 | hcpos
    · rw [Finset.card_eq_zero.mp hc0, hfc0]; simp
    · by_cases hc1 : S.card = 1
      · rw [if_pos hc1, if_neg (fun h => by omega), hc1, pow_one]
        -- `r (r - r₀³) ≤ r₀² - r₀⁴` since `(r₀ - r)(r₀ + r - r₀³) ≥ 0`.
        have h1 : r * (r - r₀ ^ 3) ≤ r₀ ^ 2 - r₀ ^ 4 := by
          have hr3 : r₀ ^ 3 ≤ r₀ := by
            calc r₀ ^ 3 ≤ r₀ ^ 1 := pow_le_pow_of_le_one hr₀0 hr₀1 (by norm_num)
              _ = r₀ := pow_one r₀
          nlinarith
        nlinarith [sq_nonneg (fc c S)]
      · rw [if_neg hc1]
        by_cases hc2 : S.card = 2
        · have he2 : Even S.card := by rw [hc2]; exact even_two
          rw [if_pos ⟨by omega, he2⟩, hc2]
          -- `r² (r² - r₀³) ≤ r₀⁴ - r₀⁵` since `(r₀² - r²)(r₀² + r² - r₀³) ≥ 0`.
          have h2 : r ^ 2 * (r ^ 2 - r₀ ^ 3) ≤ r₀ ^ 4 - r₀ ^ 5 := by
            have hr3 : r₀ ^ 3 ≤ r₀ ^ 2 := pow_le_pow_of_le_one hr₀0 hr₀1 (by norm_num)
            have hr2 : r ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hr0 hrr₀ 2
            nlinarith [sq_nonneg r, sq_nonneg r₀]
          nlinarith [sq_nonneg (fc c S)]
        · have hc3 : 3 ≤ S.card := by omega
          have hpow : r ^ S.card ≤ r₀ ^ 3 := by
            calc r ^ S.card ≤ r₀ ^ S.card := pow_le_pow_left₀ hr0 hrr₀ _
              _ ≤ r₀ ^ 3 := pow_le_pow_of_le_one hr₀0 hr₀1 hc3
          have hterm_np : r ^ S.card * (r ^ S.card - r₀ ^ 3) * fc c S ^ 2 ≤ 0 := by
            have h1 : r ^ S.card * (r ^ S.card - r₀ ^ 3) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr0 _) (by linarith)
            exact mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)
          split_ifs
          · have h2 : 0 ≤ (r₀ ^ 4 - r₀ ^ 5) * fc c S ^ 2 := mul_nonneg hcoef (sq_nonneg _)
            linarith
          · linarith
  nlinarith

end SpectralRows

end YuQ9.Tails


