-- Prove2me | solution 1 for CondGeoVerif.eq_2_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T10:55:31.094938+00:00
-- url     : https://prove2.me/submissions/3541762e-fb6b-40ae-9b40-a926ecbdc7d6

import Mathlib
import Definitions.hex_63.hex_95.Def_CondGeoVerif_risk
import Definitions.hex_36.hex_36.Def_CondGeoVerif_Mprog

open MeasureTheory

lemma condGeoVerif_eq_2_2_ind_eq {d : ℕ} (h : CondGeoVerif.Vec d → Bool) (p : CondGeoVerif.Vec d × Bool) :
    CondGeoVerif.ind (decide (h p.1 ≠ p.2)) = Set.indicator {q | h q.1 ≠ q.2} (fun _ => (1 : ℝ)) p := by
  by_cases hp : h p.1 ≠ p.2
  · simp [CondGeoVerif.ind, hp, Set.indicator_of_mem]
  · simp [CondGeoVerif.ind, hp]

lemma condGeoVerif_eq_2_2_meas {d : ℕ} (h : CondGeoVerif.Vec d → Bool) (hh : Measurable h) :
    MeasurableSet {q : CondGeoVerif.Vec d × Bool | h q.1 ≠ q.2} :=
  (measurableSet_eq_fun (hh.comp measurable_fst) measurable_snd).compl

lemma condGeoVerif_eq_2_2_risk {d : ℕ} (P : Measure (CondGeoVerif.Vec d × Bool))
    [IsProbabilityMeasure P] (h : CondGeoVerif.Vec d → Bool) (hh : Measurable h) :
    CondGeoVerif.risk P h = ∫ p, CondGeoVerif.ind (decide (h p.1 ≠ p.2)) ∂P := by
  simp_rw [condGeoVerif_eq_2_2_ind_eq h]
  rw [integral_indicator (condGeoVerif_eq_2_2_meas h hh), setIntegral_const, smul_eq_mul, mul_one]
  rfl

lemma condGeoVerif_eq_2_2_int {d : ℕ} (P : Measure (CondGeoVerif.Vec d × Bool))
    [IsProbabilityMeasure P] (h : CondGeoVerif.Vec d → Bool) (hh : Measurable h) :
    Integrable (fun p => CondGeoVerif.ind (decide (h p.1 ≠ p.2))) P := by
  simp_rw [condGeoVerif_eq_2_2_ind_eq h]
  exact (integrable_const (1 : ℝ)).indicator (condGeoVerif_eq_2_2_meas h hh)

theorem solution {d : ℕ} (P : Measure (CondGeoVerif.Vec d × Bool)) [IsProbabilityMeasure P]
    (hv hw : CondGeoVerif.Vec d → Bool) (hhv : Measurable hv) (hhw : Measurable hw) :
    CondGeoVerif.risk P hv - CondGeoVerif.risk P hw =
      ∫ p, (2 * CondGeoVerif.ind (decide (hv p.1 ≠ p.2)) - 1) *
        CondGeoVerif.ind (decide (hv p.1 ≠ hw p.1)) ∂P := by
  rw [condGeoVerif_eq_2_2_risk P hv hhv, condGeoVerif_eq_2_2_risk P hw hhw,
    ← integral_sub (condGeoVerif_eq_2_2_int P hv hhv) (condGeoVerif_eq_2_2_int P hw hhw)]
  congr 1
  funext p
  cases hv p.1 <;> cases hw p.1 <;> cases p.2 <;> simp [CondGeoVerif.ind] <;> norm_num
