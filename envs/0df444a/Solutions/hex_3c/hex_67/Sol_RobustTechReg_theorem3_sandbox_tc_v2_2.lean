-- Prove2me | solution 2 for RobustTechReg.theorem3_sandbox_tc_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T08:41:40.920542+00:00
-- url     : https://prove2.me/submissions/4c414f90-f397-464b-bc78-d899ef5b8789
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
import Theorems.hex_04.hex_c3.Thm_RobustTechReg_theorem3_sandbox_tc_finite_v2
import Theorems.hex_ab.hex_a9.Thm_RobustTechReg_theorem3_sandbox_tc_interval_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open RobustTechReg
theorem solution {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S) :
    TimeConsistent_v2 S (sandbox ℓbar) := by
  rcases L.discrete_or_continuous with h | ⟨a, b, hab, hL⟩
  · exact RobustTechReg.theorem3_sandbox_tc_finite_v2 S ℓbar hℓbar huniq h
  · exact RobustTechReg.theorem3_sandbox_tc_interval_v2 S ℓbar hℓbar huniq a b hab hL
