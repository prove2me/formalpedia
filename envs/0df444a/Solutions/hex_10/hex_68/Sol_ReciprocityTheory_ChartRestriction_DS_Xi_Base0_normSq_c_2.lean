-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Xi.Base0.normSq_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:38.053992+00:00
-- url     : https://prove2.me/submissions/2ca38a80-461c-4ed3-a754-78055c191a4b

import Definitions.hex_d2.hex_bd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_NormFixedUnitaryEntryLeOne
import Definitions.hex_fa.hex_bd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_SphericalFunctionFixedUnitaryEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexConjugate ComplexOrder
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi ReciprocityTheory.ChartRestriction.DS.Xi.Base0
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k : ℕ}
theorem solution : Complex.normSq ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
