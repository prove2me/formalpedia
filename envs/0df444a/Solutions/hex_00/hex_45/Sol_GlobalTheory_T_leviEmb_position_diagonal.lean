-- Prove2me | solution 1 for GlobalTheory.T.leviEmb_position_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:05:43.229491+00:00
-- url     : https://prove2.me/submissions/bc3e07e9-15d6-410e-b9f2-e33cf156e01a

import Mathlib
import Definitions.hex_be.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbBlockDiagonal
import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbSlotDiagonalStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_ad.hex_e8.Thm_GlobalTheory_LeviBlockExponent_leviEmb_positionElt_eq_diagonal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n i : ℕ) (hi : i + 1 ≤ n) (ϖ : kˣ),
    ((GlobalTheory.SmGL.leviEmb k (blockIndex hi) (blockScalar₂ k n i ϖ)) : Matrix (Fin n) (Fin n) k) =
      Matrix.diagonal (Function.update 1 (⟨i, by omega⟩ : Fin n) (ϖ : k)) := by
  first | exact @GlobalTheory.LeviBlockExponent.leviEmb_positionElt_eq_diagonal | exact GlobalTheory.LeviBlockExponent.leviEmb_positionElt_eq_diagonal | (intros; apply GlobalTheory.LeviBlockExponent.leviEmb_positionElt_eq_diagonal <;> assumption)
end _root_.GlobalTheory.T
