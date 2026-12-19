-- Prove2me | solution 1 for RobustTechReg.theorem3_sandbox_tc_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:19:15.52955+00:00
-- url     : https://prove2.me/submissions/38e21bb1-9ff3-49b4-b2b1-75aa47ba1337
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_04.hex_c3.Thm_RobustTechReg_theorem3_sandbox_tc_finite_v2
import Theorems.hex_ab.hex_a9.Thm_RobustTechReg_theorem3_sandbox_tc_interval_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

open RobustTechReg in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S) :
    TimeConsistent_v2 S (sandbox ℓbar) := by
  rcases L.discrete_or_continuous with hfin | ⟨a, b, hab, hL⟩
  · exact theorem3_sandbox_tc_finite_v2 S ℓbar hℓbar huniq hfin
  · exact theorem3_sandbox_tc_interval_v2 S ℓbar hℓbar huniq a b hab hL
