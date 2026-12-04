-- Prove2me | solution 1 for GlobalTheory.SmVec.dRepC_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:29:24.56172+00:00
-- url     : https://prove2.me/submissions/95aad47a-d247-4d92-9a05-d45dea84167e

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Theorems.hex_03.hex_f7.Thm_GlobalTheory_SmVec_dRep_mem
import Theorems.hex_4d.hex_b1.Thm_GlobalTheory_SmVec_parts_mem
import Theorems.hex_7d.hex_0a.Thm_GlobalTheory_SmoothAutCheck_parts_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Formalism.L2.Theta Formalism.QuantumDeterminants Matrix
open scoped ContDiff InnerProductSpace Topology
open GlobalTheory GlobalTheory.SmVec
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {G : Matrix (Fin n) (Fin n) ℂ} {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.SmVec
theorem _root_.solution (hG : IsUnit G) (hh : Gᴴ = G) (hπ : IsURepOn (UH G) π) (Z : Matrix (Fin n) (Fin n) ℂ) {w : H}
    (hw : w ∈ smSub G π) : dRepC G π Z w ∈ smSub G π :=
  add_mem (dRep_mem hG hπ hw (parts_mem hG hh Z).1) ((smSub G π).smul_mem _ (dRep_mem hG hπ hw (parts_mem hG hh Z).2))
end GlobalTheory.SmVec
