-- Prove2me | solution 1 for RobustTechReg.theorem3_sandbox_tc_finite_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:14:26.134165+00:00
-- url     : https://prove2.me/submissions/452b3899-87a1-4f5f-b66e-9232ea872526
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_33.hex_99.Thm_RobustTechReg_theorem3_tc_degenerate_prior_v2
import Theorems.hex_37.hex_ff.Thm_RobustTechReg_theorem3_stop_case_v2
import Theorems.hex_d3.hex_01.Thm_RobustTechReg_theorem3_cont_case_v2
import Theorems.hex_89.hex_e8.Thm_RobustTechReg_theorem3_cont_case_top_v2
import Theorems.hex_65.hex_2d.Thm_RobustTechReg_theorem3_stop_case_infsubsidy_v2
import Theorems.hex_20.hex_21.Thm_RobustTechReg_theorem3_cont_case_infsubsidy_v2

set_option autoImplicit false

open MeasureTheory

open RobustTechReg in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hfin : L.carrier.Finite) :
    TimeConsistent_v2 S (sandbox ℓbar) := by
  by_cases hdeg : M.prior = 0 ∨ M.prior = 1
  · exact theorem3_tc_degenerate_prior_v2 S ℓbar hℓbar huniq hdeg
  haveI := M.isProb
  have hθ0 : ∀ ω, 0 ≤ M.θ ω := fun ω => by
    rcases M.θ_binary ω with h | h <;> rw [h] <;> norm_num
  have hθ1 : ∀ ω, M.θ ω ≤ 1 := fun ω => by
    rcases M.θ_binary ω with h | h <;> rw [h] <;> norm_num
  have hint : Integrable M.θ M.P := Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hθ0 ω)]; exact hθ1 ω)
  have h0 : 0 ≤ M.prior := integral_nonneg hθ0
  have h1 : M.prior ≤ 1 := by
    have := integral_mono hint (integrable_const (1 : ℝ)) hθ1
    simpa [Model.prior] using this
  rw [not_or] at hdeg
  have hp0 : 0 < M.prior := lt_of_le_of_ne h0 (Ne.symm hdeg.1)
  have hp1 : M.prior < 1 := lt_of_le_of_ne h1 hdeg.2
  intro h hh
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, hφ, hwp, hd⟩
    by_cases hninf : NoInfSubsidy S φ
    · exact theorem3_stop_case_v2 S ℓbar hℓbar huniq hfin hp0 hp1 h hh φ hφ hwp hninf hd
    · exact theorem3_stop_case_infsubsidy_v2 S ℓbar hℓbar huniq hfin hp0 hp1 h hh φ hφ hwp
        hninf hd
  · rintro ⟨φ, hφ, hwp, hd⟩
    by_cases hninf : NoInfSubsidy S φ
    · by_cases hnt : M.P {ω | h ω < ℓbar ω ∧ ((ℓbar ω : L.Lvl) : ℝ) < L.top} = 0
      · exact theorem3_cont_case_top_v2 S ℓbar hℓbar huniq hfin hp0 hp1 h hh φ hφ hwp hninf
          hnt hd
      · exact theorem3_cont_case_v2 S ℓbar hℓbar huniq hfin hp0 hp1 h hh φ hφ hwp hninf hnt hd
    · exact theorem3_cont_case_infsubsidy_v2 S ℓbar hℓbar huniq hfin hp0 hp1 h hh φ hφ hwp
        hninf hd
