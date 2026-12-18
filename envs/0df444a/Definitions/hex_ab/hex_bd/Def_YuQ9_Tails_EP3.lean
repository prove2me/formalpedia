-- Prove2me | Definitions.hex_ab.hex_bd.Def_YuQ9_Tails_EP3
-- name    : YuQ9_Tails_EP3
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T05:43:58.178252+00:00
-- url     : https://prove2.me/theorems/abbdce17-be47-5ea0-a52e-c66096b29b5b
-- title:
--   YuQ9.Tails.EP3: verbatim lift of upstream YuQ9/Tails/EP3.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Tails/EP3.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 18 public constants, 2 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 1321-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Mathlib
import Definitions.hex_21.hex_f0.Def_QStab_Fourier_Basic
import Definitions.hex_de.hex_39.Def_QStab_Fourier_HCAux
import Definitions.hex_95.hex_f4.Def_QStab_Fourier_Hypercontractive
import Definitions.hex_1f.hex_13.Def_YuQ9_Tails_Gaussian
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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


