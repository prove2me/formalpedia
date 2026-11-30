-- Prove2me | solution 1 for section5_hermite_coefficient_error_51
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-26T20:38:10.132823+00:00
-- url     : https://prove2.me/submissions/ce1a0240-5f23-4e58-acbc-7f658e58cdc6

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_6b.hex_66.Def_QuantumLTF_Membership_Supplement_band1D53
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_0c.hex_22.Def_QuantumLTF_Membership_Supplement_bandWeight
import Definitions.hex_7c.hex_03.Def_QuantumLTF_Membership_Supplement_hermCoeff
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_d6.hex_22.Def_Section5Verified_Section5CoefficientDiscretization
import Definitions.hex_66.hex_25.Def_Section5Verified_Section5PhaseStateError
import Mathlib
import Theorems.hex_03.hex_ca.Thm_section5_continuous_coefficient_eq_hermCoeff
import Theorems.hex_87.hex_d0.Thm_section5_phase_coefficient_error_51
set_option autoImplicit false
open MeasureTheory ProbabilityTheory QuantumLTF.Membership QuantumLTF.Membership.Supplement
  QuantumLTF.Example Aux_w_53_hermite
theorem solution (n D M : ℕ) (hD : 1 ≤ D) (hM : 0 < M)
    (hsize : 64*(n:ℝ)^2*(D+1) ≤ M) (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖=1) :
    Real.sqrt (∑ a : Fin n → Fin D,
      ‖section5_sampled_phase_coefficients w D M hM a-(hermCoeff w (fun i => (a i : ℕ)) : ℂ)‖^2) ≤
      24*n*Real.sqrt ((D+1)/M)+2*(8*n/M)^(1/4:ℝ)+
        2*Real.sqrt (2*n)*Real.exp (-Real.pi*M/4) := by
  have hh := section5_phase_coefficient_error_51 n D M hD hM hsize w hw
  rw [EuclideanSpace.norm_eq] at hh
  simpa only [PiLp.sub_apply,section5_continuous_coefficient_eq_hermCoeff] using hh
