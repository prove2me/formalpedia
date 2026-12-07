-- Prove2me | solution 2 for GlobalTheory.PerpSort.mat_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:29:48.204741+00:00
-- url     : https://prove2.me/submissions/75c4a28d-3ab8-4a29-b583-5a68f5372d0b

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_6d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CdScaleIsTrueScale
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_b9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousGaussSp
import Definitions.hex_dd.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockPerpEmbeddingOfDiagonalFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding GlobalTheory.CompactDualQuot GlobalTheory.GaugeQuot GlobalTheory.Mem.Vol.Scale
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.PerpSort
theorem solution {n P Q : ℕ} {ε : Fin n → Bool} {f : Fin P ⊕ Fin Q ≃ Fin n} (hf : Sorts ε f)
    (k : Formalism.REAL.UJ ε) : (hf.equiv.symm k).mat = (Formalism.MainNotions.S.uMat k).submatrix f f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
