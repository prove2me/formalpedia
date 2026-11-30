-- Prove2me | solution 2 for ExactVacuumAtlas.EinsteinMaxwell.RN.EF.cert_of_eq
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T01:38:30.727328+00:00
-- url     : https://prove2.me/submissions/8043f587-a522-497b-8a57-742f8830c965
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_01.hex_1e.Thm_ExactVacuumAtlas_EinsteinMaxwell_RN_EF_static_residual_pullback_limit
import Theorems.hex_17.hex_35.Thm_GeneralRelativity_ReissnerNordstrom_ReissnerNordstromSpacetime_einsteinTensor_eq_maxwell
import Theorems.hex_df.hex_8f.Thm_ExactVacuumAtlas_EinsteinMaxwell_RN_EF_closed
import Theorems.hex_e9.hex_8c.Thm_ExactVacuumAtlas_EinsteinMaxwell_RN_EF_inv_mul
import Theorems.hex_a9.hex_83.Thm_ExactVacuumAtlas_EinsteinMaxwell_RN_EF_lorentz
import Theorems.hex_6b.hex_47.Thm_ExactVacuumAtlas_EinsteinMaxwell_RN_EF_maxwell
import Theorems.hex_5f.hex_98.Thm_ExactVacuumAtlas_EinsteinMaxwell_RN_isOpen_domRN

open Real Filter
open scoped ContDiff Topology
open ExactVacuumAtlas ExactVacuumAtlas.EinsteinMaxwell ExactVacuumAtlas.EinsteinMaxwell.RN
open ExactVacuumAtlas.EinsteinMaxwell.RN.EF
open GeneralRelativity GeneralRelativity.ReissnerNordstrom

private theorem radius_ne_zero {x : Pt 4} (hx : x ∈ domRN) : x 1 ≠ 0 := hx.1.ne'

private theorem sine_ne_zero {x : Pt 4} (hx : x ∈ domRN) : sin (x 2) ≠ 0 :=
  (sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2).ne'

private theorem atlas_einstein (M Q : ℝ) {x : Pt 4} (hx : x ∈ domRN) (i j : Fin 4) :
    einsteinMaxwell (gRN M (Q ^ 2)) (giRN M (Q ^ 2)) (faradayRN Q) i j x = 0 := by
  let S : ReissnerNordstromSpacetime := ⟨M, Q⟩
  obtain ⟨p, _, _, hp⟩ := static_residual_pullback_limit M Q x hx i j
  have hz (n : ℕ) (a b : Fin 4) :
      S.toCoordinateMetric.einsteinTensor (p n).x a b -
        8 * Real.pi * maxwellStressEnergyGaussian
          (S.toStaticSpherical.metricTensor (p n).x (p n).hr (p n).hf (p n).hsin)
          (S.coulombFieldStrength ((p n).x 1)) a b = 0 :=
    sub_eq_zero.mpr (S.einsteinTensor_eq_maxwell (p n) a b)
  have hl : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop
      (𝓝 (einsteinMaxwell (gRN M (Q ^ 2)) (giRN M (Q ^ 2)) (faradayRN Q) i j x)) := by
    convert hp using 1
    funext n
    symm
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    exact mul_eq_zero.mpr (Or.inr (hz n a b))
  exact tendsto_nhds_unique hl tendsto_const_nhds

theorem solution (M Q b : ℝ) (hb : b = Q ^ 2) :
    EinsteinMaxwellCertificate (gRN M b) (giRN M b) (faradayRN Q) domRN := by
  subst b
  refine {
    isOpen := isOpen_domRN
    nonempty := ⟨samplePt, by
      change 0 < (1 : ℝ) ∧ 0 < Real.pi / 2 ∧ Real.pi / 2 < Real.pi
      constructor
      · norm_num
      · constructor <;> linarith [Real.pi_pos]⟩
    symm := ?_
    inv := fun _ hx => inv_mul M (Q ^ 2) hx
    smooth := ?_
    smooth_inv := ?_
    smooth_F := ?_
    antisymm := ?_
    lorentz := fun _ hx => lorentz M (Q ^ 2) hx
    einstein := fun _ hx => atlas_einstein M Q hx
    maxwell := fun _ hx j => maxwell M (Q ^ 2) Q hx j
    closed := fun _ hx i j k => closed Q hx i j k }
  · intro x _ i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [gRN] <;>
      fun_prop (disch := (intro y hy; first
        | exact radius_ne_zero hy
        | exact pow_ne_zero _ (radius_ne_zero hy)))
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [giRN] <;>
      fun_prop (disch := (intro y hy; first
        | exact radius_ne_zero hy
        | exact pow_ne_zero _ (radius_ne_zero hy)
        | exact mul_ne_zero (pow_ne_zero _ (radius_ne_zero hy)) (pow_ne_zero _ (sine_ne_zero hy))))
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [faradayRN] <;>
      fun_prop (disch := (intro y hy; exact pow_ne_zero _ (radius_ne_zero hy)))
  · intro x _ i j
    fin_cases i <;> fin_cases j <;> simp [faradayRN, neg_div]
