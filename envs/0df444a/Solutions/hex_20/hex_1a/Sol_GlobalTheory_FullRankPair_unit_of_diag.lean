-- Prove2me | solution 1 for GlobalTheory.FullRankPair.unit_of_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:17:12.009433+00:00
-- url     : https://prove2.me/submissions/6cc356a0-c8bc-4494-8217-9dea942269e5

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_31.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankNormalFormValuation
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.FullRankPair
variable {k : Type} [Field k]
namespace GlobalTheory.FullRankPair
theorem _root_.solution {m : ℕ} (i : Fin m) (μ : k) (hμ : μ ≠ 0) :
    IsUnit (Matrix.diagonal (fun a : Fin m => if a = i then (1 : k) else μ)) := by
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro a
  split_ifs
  · exact isUnit_one
  · exact isUnit_iff_ne_zero.mpr hμ
end GlobalTheory.FullRankPair
