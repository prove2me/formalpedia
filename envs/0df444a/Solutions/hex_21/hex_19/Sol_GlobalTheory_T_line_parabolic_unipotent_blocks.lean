-- Prove2me | solution 1 for GlobalTheory.T.line_parabolic_unipotent_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:50:48.365605+00:00
-- url     : https://prove2.me/submissions/def250c0-1414-4168-9a0d-0e4cbdbd17b5

import Mathlib
import Definitions.hex_e9.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineParabolicUnipotentBlocks
import Mathlib
import Definitions.hex_15.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocIdeleEqIdl
import Definitions.hex_d9.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineParabolicUnipotentBlocksStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_49.hex_d7.Thm_GlobalTheory_LineFrame_unipRad_frame_blocks
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit
open GlobalTheory.LineFrame
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] (N m : ℕ) (hr : N = m + 2) (h2 : 2 ≤ N) (n : GL (Fin N) k),
    n ∈ unipRad k (linePlace h2) →
      ∃ (X : Matrix (Fin 1) (Fin m ⊕ Fin 1) k) (Y : Matrix (Fin m) (Fin 1) k),
        (n : Matrix (Fin N) (Fin N) k).submatrix (GlobalTheory.LineFrame.frameEquiv hr) (GlobalTheory.LineFrame.frameEquiv hr) =
          Matrix.fromBlocks 1 X 0 (Matrix.fromBlocks 1 Y 0 1) := by
  first | exact @GlobalTheory.LineFrame.unipRad_frame_blocks | exact GlobalTheory.LineFrame.unipRad_frame_blocks | (intros; apply GlobalTheory.LineFrame.unipRad_frame_blocks <;> assumption)
end _root_.GlobalTheory.T
