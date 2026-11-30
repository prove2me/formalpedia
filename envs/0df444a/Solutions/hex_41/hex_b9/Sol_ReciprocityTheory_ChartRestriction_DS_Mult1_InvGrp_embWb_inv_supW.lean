-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp.embWb_inv_supW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:05:55.723525+00:00
-- url     : https://prove2.me/submissions/74c7cf68-acbe-4a36-9968-c187a7c05815

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_b3.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupA
import Theorems.hex_31.hex_45.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_embWb_apply_offW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp
variable {k r : ℕ}
variable (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
variable {γ}
variable (hE : IsUnit (embWb k r γ).det)
include hE
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp
theorem _root_.solution (v : Fin (2 * r + k + 1) → ℂ) (hv : ∀ j, ¬ isW k r j → v j = 0) :
    ∀ j, ¬ isW k r j → ((embWb k r γ)⁻¹ *ᵥ v) j = 0 := by
  intro j hj
  have h1 : embWb k r γ *ᵥ ((embWb k r γ)⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hE, Matrix.one_mulVec]
  have h2 := embWb_apply_offW γ ((embWb k r γ)⁻¹ *ᵥ v) j hj
  rw [h1] at h2
  rw [← h2]
  exact hv j hj
end ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp
