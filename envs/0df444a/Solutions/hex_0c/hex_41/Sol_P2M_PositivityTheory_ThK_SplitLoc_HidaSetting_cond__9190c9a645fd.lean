-- Prove2me | solution 1 for P2M_PositivityTheory_ThK_SplitLoc_HidaSetting_cond__9190c9a645fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:35:50.694714+00:00
-- url     : https://prove2.me/submissions/65270686-8c95-4108-846d-6e2eb66dbf8e

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyDeepSubset
import Definitions.hex_8e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableZetaIntegrand
import Definitions.hex_70.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyConstantExtensionByZero
import Definitions.hex_fb.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsUpperProjectionInverseTranspose
import Theorems.hex_b4.hex_fa.Thm_GlobalTheory_SplitFlip_CondLE_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix Topology Filter
open scoped NNReal ENNReal Pointwise
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.GLDoubling
open GlobalTheory.IwahoriInj (Deep)
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
attribute [local instance 10000] GlobalTheory.SplitWeil.matrixMeasurableSpace
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k] {a a' : ℕ} {ϖ : kˣ} {α β ν : kˣ →* ℂˣ}
omit [MeasurableSpace k] [BorelSpace k]
namespace PositivityTheory.ThK.SplitLoc
namespace HidaSetting
theorem _root_.solution (H : HidaSetting a a' ϖ α β ν) : ∃ e, CondLE ϖ e ν := by
  obtain ⟨e, h1, h2⟩ := H.cond
  exact ⟨e, H.quot ▸ h1.div h2⟩
end HidaSetting
end PositivityTheory.ThK.SplitLoc
