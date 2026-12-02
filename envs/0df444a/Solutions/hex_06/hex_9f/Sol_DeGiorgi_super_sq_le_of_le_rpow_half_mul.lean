-- Prove2me | solution 1 for DeGiorgi.super_sq_le_of_le_rpow_half_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:10:04.370257+00:00
-- url     : https://prove2.me/submissions/f911c362-cea7-4bae-a3c6-fd650c02fa94

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
namespace DeGiorgi
theorem _root_.solution {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : c ≤ a ^ ((1 : ℝ) / 2) * b ^ ((1 : ℝ) / 2)) :
    c ^ (2 : ℕ) ≤ a * b := by
  have ha_sqrt : 0 ≤ a ^ ((1 : ℝ) / 2) := Real.rpow_nonneg ha _
  have hb_sqrt : 0 ≤ b ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hb _
  have hrhs_nonneg : 0 ≤ a ^ ((1 : ℝ) / 2) * b ^ ((1 : ℝ) / 2) :=
    mul_nonneg ha_sqrt hb_sqrt
  have hsq :
      c ^ (2 : ℕ) ≤ (a ^ ((1 : ℝ) / 2) * b ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) :=
    sq_le_sq' (by linarith) h
  have ha2 : (a ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = a := by
    rw [← Real.rpow_natCast (a ^ ((1 : ℝ) / 2)) 2]
    rw [← Real.rpow_mul ha]
    norm_num
  have hb2 : (b ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = b := by
    rw [← Real.rpow_natCast (b ^ ((1 : ℝ) / 2)) 2]
    rw [← Real.rpow_mul hb]
    norm_num
  calc
    c ^ (2 : ℕ) ≤ (a ^ ((1 : ℝ) / 2) * b ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) := hsq
    _ = a * b := by rw [mul_pow, ha2, hb2]
end DeGiorgi
