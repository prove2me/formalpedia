-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.aesm_of_contOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:39:33.022512+00:00
-- url     : https://prove2.me/submissions/766ea767-13de-4acc-a3d3-e4204918ebbf

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA
import Theorems.hex_dd.hex_2d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_gv_meas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
variable {μ : Measure (Mt k r)}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] (hμ : μ (GV k r)ᶜ = 0) {f : Mat k r → E}
    (hf : ContinuousOn f (GV k r)) : AEStronglyMeasurable (fun x : Mt k r => f (Matrix.of x)) μ := by
  have hae : ∀ᵐ x ∂μ, x ∈ (GV k r : Set (Mt k r)) := ae_iff.mpr hμ
  have hf' : ContinuousOn (fun x : Mt k r => f (Matrix.of x)) (GV k r) := hf
  have h := hf'.aestronglyMeasurable (μ := μ) gv_meas
  first
  | (erw [Measure.restrict_eq_self_of_ae_mem hae] at h; exact h)
  | exact (Measure.restrict_eq_self_of_ae_mem (s := (GV k r : Set (Mat k r))) hae) ▸ h
end ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
