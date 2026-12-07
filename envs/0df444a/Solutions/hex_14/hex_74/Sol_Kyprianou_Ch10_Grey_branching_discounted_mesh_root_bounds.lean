-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_discounted_mesh_root_bounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T18:16:13.87948+00:00
-- url     : https://prove2.me/submissions/032a111d-4822-4ec0-b387-9f2ef1b1487a

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_5a.hex_68.Thm_Kyprianou_Ch10_Grey_uniform_branching_cumulant_local_step
import Theorems.hex_1a.hex_18.Thm_Kyprianou_Ch10_Grey_monotone_mesh_iteration_bounds
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Mathlib.Analysis.Convex.Jensen

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey

theorem solution (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (hm : ∀ h : Time, Monotone (u h))
    (hk : T.killing = 0) (q r a b : Time) (hq : 0 < q)
    (hr : Mechanism.psi T r = (q : ℝ)) (ha : a < r) (hb : r < b) :
    ∃ ε d : Time, 0 < ε ∧ 0 < d ∧ ∀ h : Time, 0 < h → h < d → ∀ n : ℕ,
      let F := fun z : Time => q*h + (u h z).toNNReal
      min a ((n : Time)*(ε*h)) ≤ (F^[n]) 0 ∧ (F^[n]) 0 ≤ b := by
  let ψ := fun z : ℝ => Mechanism.psi T z.toNNReal
  have hψ : Continuous ψ := (branching_psi_continuous_convex T).2.1.comp continuous_real_toNNReal
  have hV := (branching_psi_continuous_convex T).2.2
  have h0 : Mechanism.psi T 0 = 0 := by simp [Mechanism.psi,Mechanism.jumpIntegrand,hk]
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hrR : 0 < (r : ℝ) := by exact_mod_cast (zero_le.trans_lt ha)
  have haR : (a : ℝ) < (r : ℝ) := by exact_mod_cast ha
  have hbR : (r : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hA : Mechanism.psi T a < (q : ℝ) := by
    by_cases h : a = 0
    · simpa [h,h0] using hqR
    have hpa : 0 < (a : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr h)
    have H := hV.secant_mono_aux1 (x := (0 : ℝ)) (y := (a : ℝ)) (z := (r : ℝ))
      (by simp) r.coe_nonneg hpa haR
    simp only [Real.toNNReal_zero,Real.toNNReal_coe,h0,hr,sub_zero,mul_zero,zero_add] at H
    exact (lt_of_mul_lt_mul_left (H.trans_lt (mul_lt_mul_of_pos_right haR hqR)) hrR.le)
  have hB : (q : ℝ) < Mechanism.psi T b := by
    have H := hV.secant_mono_aux1 (x := (0 : ℝ)) (y := (r : ℝ)) (z := (b : ℝ))
      (by simp) b.coe_nonneg hrR hbR
    simp only [Real.toNNReal_zero,Real.toNNReal_coe,h0,hr,sub_zero,mul_zero,zero_add] at H
    exact lt_of_mul_lt_mul_left ((mul_lt_mul_of_pos_right hbR hqR).trans_le (by simpa [mul_comm] using H)) hrR.le
  let e := min ((q : ℝ)-max 0 (Mechanism.psi T a)) (Mechanism.psi T b-(q : ℝ))/2
  have he : 0 < e := half_pos (lt_min (sub_pos.mpr (max_lt hqR hA)) (sub_pos.mpr hB))
  have hE₁ : 2*e ≤ (q : ℝ)-max 0 (Mechanism.psi T a) := by dsimp [e]; linarith [min_le_left ((q : ℝ)-max 0 (Mechanism.psi T a)) (Mechanism.psi T b-(q : ℝ))]
  have hE₂ : 2*e ≤ Mechanism.psi T b-(q : ℝ) := by dsimp [e]; linarith [min_le_right ((q : ℝ)-max 0 (Mechanism.psi T a)) (Mechanism.psi T b-(q : ℝ))]
  obtain ⟨d,hd,hStep⟩ := uniform_branching_cumulant_local_step T u hu hm hψ b e he
  refine ⟨e.toNNReal,d,Real.toNNReal_pos.mpr he,hd,?_⟩
  intro h hh hd' n
  let F := fun z : Time => q*h + (u h z).toNNReal
  have hComm (z : Time) : (F z : ℝ) = (q : ℝ)*(h : ℝ) + u h z := by
    simp [F,Real.coe_toNNReal _ (hu.2 h h.coe_nonneg z).1]
  have hFb : F b ≤ b := by
    rw [← NNReal.coe_le_coe,hComm]
    have H := (abs_le.mp (hStep h b hh hd' le_rfl)).2
    nlinarith [mul_nonneg h.coe_nonneg he.le,mul_nonneg (show 0 ≤ (h : ℝ) from h.coe_nonneg) (show 0 ≤ Mechanism.psi T b-(q : ℝ)-2*e by linarith)]
  have hFa (z : Time) (hz : z ≤ a) : z + e.toNNReal*h ≤ F z := by
    have H := (abs_le.mp (hStep h z hh hd' (hz.trans (ha.trans hb).le))).1
    have hCeil : Mechanism.psi T z ≤ max 0 (Mechanism.psi T a) := by
      have J := hV.le_max_of_mem_Icc (show (0 : ℝ) ∈ Ici 0 by simp) a.coe_nonneg
        (show (z : ℝ) ∈ Icc (0 : ℝ) (a : ℝ) from ⟨z.coe_nonneg,by exact_mod_cast hz⟩)
      simpa [h0] using J
    rw [← NNReal.coe_le_coe,NNReal.coe_add,NNReal.coe_mul,Real.coe_toNNReal _ he.le,hComm]
    nlinarith [mul_nonneg h.coe_nonneg (show 0 ≤ (q : ℝ)-Mechanism.psi T z-2*e by linarith)]
  have hFm : Monotone F := fun x y H => add_le_add le_rfl (Real.toNNReal_mono (hm h H))
  exact monotone_mesh_iteration_bounds F hFm a b (e.toNNReal*h) hFb hFa n
