-- Prove2me | solution 1 for GlobalTheory.T.cuspidal_piTensor_no_blockUnipotent_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:44:43.626891+00:00
-- url     : https://prove2.me/submissions/5b9d655e-35ec-4e5e-9fb2-ccacdd636f61

import Mathlib
import Definitions.hex_36.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalPiTensorNoBlockUnipotentFixed
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_ef.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTensorBlockExt
import Definitions.hex_8e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalPiTensorNoBlockUnipotentFixedStatement
import Theorems.hex_11.hex_83.Thm_GlobalTheory_HcIrr_cuspidal_tensor_no_unip_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Polynomial Formalism.IrreducibleCountingLemmas.TYPES Formalism.L2.DIV GlobalTheory.HcIrr
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (r s : ℕ) (b : Fin r → Fin s) (lam : ∀ c : Fin s, FDRep ℂ (GL {i // b i = c} K)), (∀ c, IsCuspidal K (lam c)) → ∀ S : Finset (Fin r), (∃ i j, natBlocks b i = natBlocks b j ∧ i ∈ S ∧ j ∉ S) → ∀ y : PiTensorProduct ℂ (fun c => (lam c : Type)), (∀ u : blockTri (κ := K) (natBlocks b), (∀ i j, ((u : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) i j ≠ (1 : Matrix (Fin r) (Fin r) K) i j → natBlocks b i = natBlocks b j ∧ i ∈ S ∧ j ∉ S) → leviTensor b lam u y = y) → y = 0 := by
  first | exact @GlobalTheory.HcIrr.cuspidal_tensor_no_unip_fixed | exact GlobalTheory.HcIrr.cuspidal_tensor_no_unip_fixed | (intros; apply GlobalTheory.HcIrr.cuspidal_tensor_no_unip_fixed <;> assumption)
end _root_.GlobalTheory.T
