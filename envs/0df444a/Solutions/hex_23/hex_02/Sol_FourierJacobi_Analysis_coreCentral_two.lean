-- Prove2me | solution 1 for FourierJacobi.Analysis.coreCentral_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:38:39.529797+00:00
-- url     : https://prove2.me/submissions/a6c017ff-c92b-484c-8a5d-a11f09713f1c

import Definitions.hex_2c.hex_f9.Def_FourierJacobi_Analysis_ExplicitKernel
import Definitions.hex_d2.hex_de.Def_FourierJacobi_Measure_PaperMultiplicativeHaar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_66.hex_35.Def_FourierJacobi_Analysis_HaarKernel
import Theorems.hex_92.hex_4d.Thm_FourierJacobi_Analysis_coreScaleExponent_coe
import Theorems.hex_b7.hex_a2.Thm_FourierJacobi_Analysis_coreCentral_zero
import Theorems.hex_f4.hex_90.Thm_FourierJacobi_Analysis_coreCentral_one
import Theorems.hex_71.hex_f0.Thm_FourierJacobi_Valuations_actualEntryInteger_coe
import Theorems.hex_d8.hex_52.Thm_FourierJacobi_Valuations_actualMinorInteger_coe
import Theorems.hex_6f.hex_25.Thm_FourierJacobi_Valuations_localFieldValuation_zero
attribute [local simp] FourierJacobi.Valuations.actualEntryInteger_coe
attribute [local simp] FourierJacobi.Valuations.actualMinorInteger_coe
attribute [local simp] FourierJacobi.Valuations.localFieldValuation_zero


attribute [local simp] FourierJacobi.Analysis.coreScaleExponent_coe
attribute [local simp] FourierJacobi.Analysis.coreCentral_zero
attribute [local simp] FourierJacobi.Analysis.coreCentral_one

set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Algebra FourierJacobi.Valuations
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
namespace FourierJacobi.Analysis
theorem _root_.solution (π : Kˣ) : coreCentral K π 2 = (π : K) ^ (-2 : ℤ) := by
  simp [coreCentral]
end FourierJacobi.Analysis
