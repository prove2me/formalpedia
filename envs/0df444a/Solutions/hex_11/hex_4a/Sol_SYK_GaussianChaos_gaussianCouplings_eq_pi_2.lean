-- Prove2me | solution 2 for SYK.GaussianChaos.gaussianCouplings_eq_pi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:04.738488+00:00
-- url     : https://prove2.me/submissions/e81b45e1-d4e1-4d78-b3ee-6f4a246b4dd7

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_02.hex_55.Def_SYK_Probability_GaussianChaos_CoefficientIBP
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]
theorem solution :
    gaussianCouplings ι = Measure.pi (fun _ : ι => gaussianReal 0 1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
