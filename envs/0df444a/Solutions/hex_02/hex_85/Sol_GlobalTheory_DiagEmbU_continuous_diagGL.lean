-- Prove2me | solution 1 for GlobalTheory.DiagEmbU.continuous_diagGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:52:10.061012+00:00
-- url     : https://prove2.me/submissions/3406b0b3-16f4-4352-8dc6-c6af237e6f5e

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeltaTApply
import Definitions.hex_e2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousUnitaryDiagonalEmbeddingDoubled
import Theorems.hex_60.hex_27.Thm_GlobalTheory_DiagEmbU_continuous_dg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.DiagEmbU
variable {A : Type} [CommRing A] {n : ℕ}
namespace GlobalTheory.DiagEmbU
theorem _root_.solution [TopologicalSpace A] : Continuous (diagGL (A := A) (n := n)) :=
  Continuous.units_map _ continuous_dg
end GlobalTheory.DiagEmbU
