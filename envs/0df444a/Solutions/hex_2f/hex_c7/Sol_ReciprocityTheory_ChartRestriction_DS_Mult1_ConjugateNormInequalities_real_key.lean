-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateNormInequalities.real_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:29:21.308484+00:00
-- url     : https://prove2.me/submissions/b9cb837b-bdac-4ca1-83a4-6ab0638806f3

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JPairsA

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateNormInequalities
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateNormInequalities
theorem _root_.solution {A B X c a b : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hX : 0 < X) (hc : 0 < c) (hb : 0 ≤ b)
    (hab : b ≤ a) (hXle : X ≤ c * (B * A)) :
    A ^ (-a) * B ^ (-a) ≤ (X * c⁻¹) ^ (-(a - b)) * B ^ (-b) := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hP : 0 < B * A := mul_pos hB0 hA0
  have e1 : A ^ (-a) * B ^ (-a) = (B * A) ^ (-(a - b)) * (B * A) ^ (-b) := by
    rw [← Real.rpow_add hP, Real.mul_rpow hB0.le hA0.le, mul_comm]; ring_nf
  rw [e1]
  have hXc : 0 < X * c⁻¹ := mul_pos hX (inv_pos.2 hc)
  have h1 : (B * A) ^ (-(a - b)) ≤ (X * c⁻¹) ^ (-(a - b)) := by
    refine Real.rpow_le_rpow_of_nonpos hXc ?_ (by linarith)
    rw [mul_inv_le_iff₀ hc]; linarith [hXle]
  have h2 : (B * A) ^ (-b) ≤ B ^ (-b) :=
    Real.rpow_le_rpow_of_nonpos hB0 (by nlinarith) (by linarith)
  exact mul_le_mul h1 h2 (Real.rpow_nonneg hP.le _) (Real.rpow_nonneg hXc.le _)
end ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateNormInequalities
