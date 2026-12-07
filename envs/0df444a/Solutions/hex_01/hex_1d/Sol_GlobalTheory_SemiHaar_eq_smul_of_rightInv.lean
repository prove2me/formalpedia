-- Prove2me | solution 1 for GlobalTheory.SemiHaar.eq_smul_of_rightInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:02:51.664469+00:00
-- url     : https://prove2.me/submissions/d6ff25c7-e83d-4f96-b102-86e309cf869b

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_eb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SemiMeasIsMulLeftInvariant
import Definitions.hex_ac.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SemiMeasFiniteOnCompactsAndOpenPos
import Definitions.hex_9e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqSemiMeasOfCovolOne
import Theorems.hex_ef.hex_b5.Thm_GlobalTheory_SemiHaar_invInv_of_rightInv
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_BesselChar_Unip_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Function GlobalTheory.MixPer
open scoped Pointwise NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SemiHaar
variable {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [LocallyCompactSpace N]
  [SecondCountableTopology N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
namespace GlobalTheory.SemiHaar
theorem _root_.solution (κ l : Measure N) [κ.IsHaarMeasure] [κ.IsMulRightInvariant] [l.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts l] : ∃ c : ℝ≥0, l = c • κ := by
  haveI := invInv_of_rightInv κ
  haveI : IsFiniteMeasureOnCompacts l.inv := Measure.IsFiniteMeasureOnCompacts.map l (Homeomorph.inv N)
  have hc := Measure.isMulLeftInvariant_eq_smul l.inv κ
  refine ⟨Measure.haarScalarFactor l.inv κ, ?_⟩
  generalize Measure.haarScalarFactor l.inv κ = c at hc
  rw [← Measure.inv_inv l, hc]
  conv_rhs => rw [← Measure.inv_eq_self κ]
  exact Measure.map_smul _ _ _
end GlobalTheory.SemiHaar
