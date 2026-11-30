-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertSignedCompoundPoissonIndependentLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:46:08.24642+00:00
-- url     : https://prove2.me/submissions/55aa5485-32ea-4de2-941d-e554be030854

import Theorems.hex_4e.hex_65.Thm_Kyprianou_Ch03_momentCompoundPoissonCharFunV1
import Theorems.hex_1e.hex_db.Thm_KSATSingleFlip_Connect_compound_poisson_probability
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Group.Convolution
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

/-- A signed finite compound Poisson law is the difference of two independent compound Poisson sums. -/
theorem solution (mu nu : Measure Real) [IsFiniteMeasure mu] [IsFiniteMeasure nu] :
    KSATSingleFlip.Connect.compoundPoisson (mu + nu.map (fun x : Real => -x)) =
      ((KSATSingleFlip.Connect.compoundPoisson mu).prod
        (KSATSingleFlip.Connect.compoundPoisson nu)).map
        (fun p : Real × Real => p.1-p.2) := by
  let C := KSATSingleFlip.Connect.compoundPoisson
  let v := nu.map (fun x : Real => -x)
  letI : IsProbabilityMeasure (C mu) := ⟨KSATSingleFlip.Connect.compound_poisson_probability mu⟩
  letI : IsProbabilityMeasure (C nu) := ⟨KSATSingleFlip.Connect.compound_poisson_probability nu⟩
  letI : IsProbabilityMeasure (C v) := ⟨KSATSingleFlip.Connect.compound_poisson_probability v⟩
  letI : IsProbabilityMeasure (C (mu+v)) :=
    ⟨KSATSingleFlip.Connect.compound_poisson_probability (mu+v)⟩
  have hneg : C v = (C nu).map (fun x : Real => -x) := by
    apply Measure.ext_of_charFun
    funext q
    change charFun (C v) q = _
    rw [show (fun x : Real => -x) = ((-1 : Real)*·) from by funext x; ring,
      charFun_map_mul,Kyprianou.Ch03.momentCompoundPoissonCharFunV1,
      Kyprianou.Ch03.momentCompoundPoissonCharFunV1]
    congr 1
    rw [integral_map (by fun_prop : AEMeasurable (fun x : Real => -x) nu)
      (by fun_prop)]
    apply integral_congr_ae
    filter_upwards with x
    congr 2
    push_cast
    ring
  have hsum : C (mu+v) = (C mu).conv (C v) := by
    apply Measure.ext_of_charFun
    funext q
    rw [charFun_conv,Kyprianou.Ch03.momentCompoundPoissonCharFunV1,
      Kyprianou.Ch03.momentCompoundPoissonCharFunV1,
      Kyprianou.Ch03.momentCompoundPoissonCharFunV1,← Complex.exp_add]
    congr 1
    apply integral_add_measure
    all_goals
      apply Integrable.of_bound (C := 2)
      · exact (by fun_prop : Measurable
          (fun x : Real => Complex.exp (Complex.I * ((q*x : Real) : Complex)) - 1)).aestronglyMeasurable
      · filter_upwards with x
        have he : ‖Complex.exp (Complex.I * ((q*x : Real) : Complex))‖ = 1 := by
          rw [Complex.norm_exp]
          simp [Complex.mul_re,Complex.mul_im]
        calc
          _ ≤ ‖Complex.exp (Complex.I * ((q*x : Real) : Complex))‖ + ‖(1 : Complex)‖ :=
            norm_sub_le _ _
          _ = 2 := by rw [he,norm_one]; norm_num
  rw [show KSATSingleFlip.Connect.compoundPoisson (mu + nu.map (fun x : Real => -x)) =
      C (mu+v) from rfl,hsum,hneg,Measure.conv]
  have he := Measure.map_prod_map (C mu) (C nu) measurable_id measurable_neg
  rw [Measure.map_id] at he
  rw [he]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
