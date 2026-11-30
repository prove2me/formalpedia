-- Prove2me | solution 1 for GlobalTheory.DegAsm.PerDat.sum_le_of_fibres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:28:09.705135+00:00
-- url     : https://prove2.me/submissions/213e1248-ece0-4a48-93fa-21e1f06b6faa

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_d0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsIntegralOfMulMem
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairScalarEqQuotIdealsNormLeStatement
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_65.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHermFramePairNormalFormMovedByIsometryStatement
import Definitions.hex_5b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormUniqueUpToUnipotentStatement
import Definitions.hex_28.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SignedBlockAntidiagWithLeadingMinorsEncardLeStatement
import Definitions.hex_30.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvVolPos
import Definitions.hex_71.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumWeightsInequivalentHermFrameTermsLeStatement
import Definitions.hex_70.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EmbeddedDatumInvariantUnderUnipotentStatement
import Definitions.hex_c5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFrameVectorMemCommonSubspace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegAsm GlobalTheory.DegAsm.PerDat
namespace GlobalTheory.DegAsm.PerDat
theorem _root_.solution {ι α : Type} [DecidableEq α] (s : Finset ι) (k : ι → α) (f : ι → ℝ) (B M : ℝ) (hB : 0 ≤ B)
    (hM : ((s.image k).card : ℝ) ≤ M) (h : ∀ i₀ ∈ s, ∑ i ∈ s.filter (fun i => k i = k i₀), f i ≤ B) :
    ∑ i ∈ s, f i ≤ M * B := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := k) (t := s.image k) (fun i hi => Finset.mem_image_of_mem k hi)]
  refine (Finset.sum_le_card_nsmul _ _ B fun y hy => ?_).trans ?_
  · obtain ⟨i₀, hi, rfl⟩ := Finset.mem_image.1 hy
    exact h i₀ hi
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hM hB
end GlobalTheory.DegAsm.PerDat
