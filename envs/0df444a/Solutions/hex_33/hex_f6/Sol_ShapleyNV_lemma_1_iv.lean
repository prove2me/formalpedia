-- Prove2me | solution 1 for ShapleyNV.lemma_1_iv
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:36:18.343174+00:00
-- url     : https://prove2.me/submissions/086c4000-9830-4eb4-abcf-14c04d1ec975

import Mathlib
import Definitions.hex_9e.hex_94.Def_ShapleyNV_shapley

open MeasureTheory NNReal ENNReal

namespace ShapleyNV

theorem weight_lip_aux (a b a' b' δ d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 < d) (hab : d ≤ a + b) (hab' : d ≤ a' + b') (h1 : |a - a'| ≤ δ) (h2 : |b - b'| ≤ δ) :
    |b / (a + b) - b' / (a' + b')| * d ≤ δ := by
  have hp : 0 < a + b := by linarith
  have hp' : 0 < a' + b' := by linarith
  rw [div_sub_div _ _ hp.ne' hp'.ne', abs_div, abs_of_pos (mul_pos hp hp')]
  have key : |b * (a' + b') - (a + b) * b'| ≤ (a + b) * δ := by
    have : b * (a' + b') - (a + b) * b' = b * (a' - a) + a * (b - b') := by ring
    rw [this]
    calc |b * (a' - a) + a * (b - b')| ≤ |b * (a' - a)| + |a * (b - b')| := abs_add_le _ _
      _ = b * |a - a'| + a * |b - b'| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg ha, abs_sub_comm a' a]
      _ ≤ b * δ + a * δ := by gcongr
      _ = (a + b) * δ := by ring
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) h1
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hp hp')]
  calc |b * (a' + b') - (a + b) * b'| * d ≤ (a + b) * δ * d :=
        mul_le_mul_of_nonneg_right key hd.le
    _ ≤ (a + b) * δ * (a' + b') := by gcongr
    _ = δ * ((a + b) * (a' + b')) := by ring

theorem shapleyA_lip {X : Type*} [MetricSpace X] (D : Data X) (y : Fin D.K → ℝ)
    (L : ℝ≥0) (hL : ∀ j k, j ≠ k → |y j - y k| ≤ L * dist (D.xhat j) (D.xhat k)) (j k : Fin D.K) :
    LipschitzWith L (shapleyA D y j k) := by
  apply LipschitzWith.of_dist_le_mul
  intro x x'
  unfold shapleyA
  by_cases hjk : j = k
  · simp only [hjk, if_true, dist_self]; positivity
  simp only [hjk, if_false, Real.dist_eq]
  have hd : 0 < dist (D.xhat j) (D.xhat k) :=
    dist_pos.mpr (fun h => hjk (D.xhat_inj h))
  set d := dist (D.xhat j) (D.xhat k)
  set a := dist x (D.xhat j)
  set b := dist x (D.xhat k)
  set a' := dist x' (D.xhat j)
  set b' := dist x' (D.xhat k)
  have hab : d ≤ a + b := by
    have := dist_triangle (D.xhat j) x (D.xhat k); rw [dist_comm (D.xhat j) x] at this; linarith
  have hab' : d ≤ a' + b' := by
    have := dist_triangle (D.xhat j) x' (D.xhat k); rw [dist_comm (D.xhat j) x'] at this; linarith
  have h1 : |a - a'| ≤ dist x x' := by
    have := abs_dist_sub_le x x' (D.xhat j); exact this
  have h2 : |b - b'| ≤ dist x x' := abs_dist_sub_le x x' (D.xhat k)
  have hw := weight_lip_aux a b a' b' (dist x x') d dist_nonneg dist_nonneg
    hd hab hab' h1 h2
  have hp : 0 < a + b := by linarith
  have hp' : 0 < a' + b' := by linarith
  have e1 : b / (a + b) * y j + a / (a + b) * y k = y k + b / (a + b) * (y j - y k) := by
    field_simp; ring
  have e2 : b' / (a' + b') * y j + a' / (a' + b') * y k = y k + b' / (a' + b') * (y j - y k) := by
    field_simp; ring
  rw [e1, e2]
  have : y k + b / (a + b) * (y j - y k) - (y k + b' / (a' + b') * (y j - y k))
      = (b / (a + b) - b' / (a' + b')) * (y j - y k) := by ring
  rw [this, abs_mul]
  have hy := hL j k hjk
  calc |b / (a + b) - b' / (a' + b')| * |y j - y k|
      ≤ |b / (a + b) - b' / (a' + b')| * (L * d) := by gcongr
    _ = L * (|b / (a + b) - b' / (a' + b')| * d) := by ring
    _ ≤ L * dist x x' := by gcongr

theorem lip_sup' {X : Type*} [PseudoMetricSpace X] {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (L : ℝ≥0) (f : ι → X → ℝ) (hf : ∀ i, LipschitzWith L (f i)) :
    LipschitzWith L (fun x => s.sup' hs (fun i => f i x)) := by
  rw [LipschitzWith.iff_le_add_mul]
  intro x x'
  apply Finset.sup'_le
  intro i hi
  have := (LipschitzWith.iff_le_add_mul.mp (hf i)) x x'
  have h2 : f i x' ≤ s.sup' hs (fun i => f i x') := Finset.le_sup' (fun i => f i x') hi
  linarith

theorem lip_inf' {X : Type*} [PseudoMetricSpace X] {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (L : ℝ≥0) (f : ι → X → ℝ) (hf : ∀ i, LipschitzWith L (f i)) :
    LipschitzWith L (fun x => s.inf' hs (fun i => f i x)) := by
  rw [LipschitzWith.iff_le_add_mul]
  intro x x'
  have : s.inf' hs (fun i => f i x) - L * dist x x' ≤ s.inf' hs (fun i => f i x') := by
    apply Finset.le_inf'
    intro i hi
    have := (LipschitzWith.iff_le_add_mul.mp (hf i)) x x'
    have h2 : s.inf' hs (fun i => f i x) ≤ f i x := Finset.inf'_le (fun i => f i x) hi
    linarith
  linarith

end ShapleyNV

theorem solution {X : Type*} [MetricSpace X] (D : ShapleyNV.Data X) (y : Fin D.K → ℝ)
    (_hy : ∀ k, 0 ≤ y k) (L : ℝ≥0)
    (hL : ∀ j k, j ≠ k → |y j - y k| ≤ L * dist (D.xhat j) (D.xhat k)) :
    LipschitzWith L (ShapleyNV.shapley D y) := by
  unfold ShapleyNV.shapley
  exact ShapleyNV.lip_inf' _ _ L _ (fun j =>
    ShapleyNV.lip_sup' _ _ L _ (fun k => ShapleyNV.shapleyA_lip D y L hL j k))
