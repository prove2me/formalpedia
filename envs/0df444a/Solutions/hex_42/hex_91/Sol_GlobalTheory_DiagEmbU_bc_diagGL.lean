-- Prove2me | solution 1 for GlobalTheory.DiagEmbU.bc_diagGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:52:54.691435+00:00
-- url     : https://prove2.me/submissions/51409dcf-af61-4d86-a705-1452e7ef421d

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeltaTApply
import Definitions.hex_e2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousUnitaryDiagonalEmbeddingDoubled
import Theorems.hex_cd.hex_ad.Thm_GlobalTheory_DiagEmbU_dg_map
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
theorem _root_.solution {B : Type} [CommRing B] (φ : A →+* B) (g : GL (Fin n) A) :
    Formalism.UG.bc φ (diagGL g) = diagGL (Formalism.UG.bc φ g) := by
  ext : 1
  exact dg_map φ _
end GlobalTheory.DiagEmbU
