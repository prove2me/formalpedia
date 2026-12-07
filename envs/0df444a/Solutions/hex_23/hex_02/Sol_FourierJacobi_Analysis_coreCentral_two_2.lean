-- Prove2me | solution 2 for FourierJacobi.Analysis.coreCentral_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:25.819734+00:00
-- url     : https://prove2.me/submissions/3198a95a-8391-4ab6-821b-45f643ce3764

import Definitions.hex_2c.hex_f9.Def_FourierJacobi_Analysis_ExplicitKernel
import Definitions.hex_d2.hex_de.Def_FourierJacobi_Measure_PaperMultiplicativeHaar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_66.hex_35.Def_FourierJacobi_Analysis_HaarKernel
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Algebra FourierJacobi.Valuations
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
theorem solution (π : Kˣ) : coreCentral K π 2 = (π : K) ^ (-2 : ℤ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
