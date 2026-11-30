-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.swap_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:05:34.33812+00:00
-- url     : https://prove2.me/submissions/8593e9d3-3e7a-4f26-a8f2-f3caf4e2ffaf

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_72.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproA
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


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
open scoped ENNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
theorem _root_.solution {Y P E : Type*} [MeasurableSpace Y] [MeasurableSpace P] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (μ : Measure Y) (ν : Measure P) [SFinite μ] [SFinite ν]
    (f : Y → ℂ) (K : Y → P → E) (hint : Integrable (fun q : Y × P => f q.1 • K q.1 q.2) (μ.prod ν)) :
    ∫ y, f y • ∫ p, K y p ∂ν ∂μ = ∫ p, ∫ y, f y • K y p ∂μ ∂ν := by
  simp_rw [← integral_smul]
  exact integral_integral_swap hint
end ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
