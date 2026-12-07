-- Prove2me | solution 1 for GlobalTheory.LeviEmbHC.mid_ne_y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:03:56.121546+00:00
-- url     : https://prove2.me/submissions/c4f443de-0a02-4bea-a9b3-26d51afd7ca8

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundTuple
import Definitions.hex_b1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementForm
import Definitions.hex_9d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingHyperbolicSecond
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_7f.hex_1c.Thm_GlobalTheory_LeviHC_blk_mid
import Theorems.hex_8c.hex_be.Thm_GlobalTheory_LeviHC_blk_y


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open GlobalTheory GlobalTheory.LeviEmbHC
open Matrix GlobalTheory.DoubledPlaneEmb
variable {E : Type} [Field E] {n n₁ : ℕ}
namespace GlobalTheory.LeviEmbHC
theorem _root_.solution (k : Fin n₁) : mid k ≠ Fin.natAdd (1 + n₁) (0 : Fin 1) := fun h => by
  have := congrArg (blk n₁) h
  rw [blk_mid, blk_y] at this
  exact absurd this (by norm_num)
end GlobalTheory.LeviEmbHC
