-- Prove2me | solution 1 for DeGiorgi.sobolev_smooth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:34:57.357263+00:00
-- url     : https://prove2.me/submissions/4f02ac80-f868-437e-bb4d-a3d955dcf1d4

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
section
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
private lemma sobolev_exp_pos {p : ℝ} (hp : 1 ≤ p) (hpd : p < (d : ℝ)) :
    0 < (d : ℝ) * p / ((d : ℝ) - p) := by
  apply div_pos
  · exact mul_pos (Nat.cast_pos.mpr (NeZero.pos d)) (by linarith)
  · linarith
private lemma sobolev_exponent_relation
    {p : ℝ} (hp : 0 < p) (hpd : p < (d : ℝ)) :
    ((d : ℝ) * p / ((d : ℝ) - p))⁻¹ = p⁻¹ - (d : ℝ)⁻¹ := by
  let _ := (inferInstance : NeZero d)
  have hd : (0 : ℝ) < d := lt_trans hp hpd
  rw [inv_div, inv_sub_inv (ne_of_gt hp) (ne_of_gt hd)]
  field_simp
private lemma sobolev_exponent_nnreal_relation
    {p : ℝ} (hp : 1 ≤ p) (hpd : p < (d : ℝ)) :
    let p_nn : ℝ≥0 := Real.toNNReal p
    let p'_nn : ℝ≥0 := Real.toNNReal ((d : ℝ) * p / ((d : ℝ) - p))
    (p'_nn : ℝ)⁻¹ = (p_nn : ℝ)⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹ := by
  simp only [finrank_euclideanSpace_fin]
  rw [Real.coe_toNNReal _ (by linarith : 0 ≤ p),
    Real.coe_toNNReal _ (sobolev_exp_pos hp hpd).le]
  exact sobolev_exponent_relation (by linarith) hpd
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution {p : ℝ} (hp : 1 ≤ p) (hpd : p < (d : ℝ))
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hu_cpt : HasCompactSupport u) :
    eLpNorm u (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) volume ≤
    ENNReal.ofReal (C_gns d p) *
      eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) volume := by
  set p_nn : ℝ≥0 := Real.toNNReal p with hp_nn_def
  set p'_nn : ℝ≥0 := Real.toNNReal ((d : ℝ) * p / ((d : ℝ) - p)) with hp'_nn_def
  have hp_nn_ge : (1 : ℝ≥0) ≤ p_nn := by
    rwa [← Real.toNNReal_one, Real.toNNReal_le_toNNReal_iff (by linarith)]
  have hd_pos : 0 < Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]
    exact NeZero.pos d
  have hrel : (p'_nn : ℝ)⁻¹ = (p_nn : ℝ)⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹ :=
    sobolev_exponent_nnreal_relation hp hpd
  have hmain := MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq
    (F := ℝ) (μ := (volume : Measure E)) hu hu_cpt hp_nn_ge hd_pos hrel
  have hp_real : (p_nn : ℝ) = p := Real.coe_toNNReal p (by linarith)
  have hp_conv : (p_nn : ℝ≥0∞) = ENNReal.ofReal p := by
    simp [p_nn, ENNReal.ofReal, Real.toNNReal]
  have hp'_conv : (p'_nn : ℝ≥0∞) = ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p)) := by
    simp [p'_nn, ENNReal.ofReal, Real.toNNReal]
  rw [hp_conv, hp'_conv, hp_real] at hmain
  calc
    eLpNorm u (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) volume
      ≤ ↑(MeasureTheory.SNormLESNormFDerivOfEqConst (F := ℝ) (μ := (volume : Measure E)) p) *
          eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) volume := hmain
    _ = ENNReal.ofReal (C_gns d p) *
          eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) volume := by
        congr 1
        simp only [C_gns]
        exact (ENNReal.ofReal_coe_nnreal).symm
end DeGiorgi
