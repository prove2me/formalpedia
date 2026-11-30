-- Prove2me | solution 1 for GlobalTheory.HcIrr.leviTensor_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:54:16.197037+00:00
-- url     : https://prove2.me/submissions/c3922664-87df-4cfb-bdb9-67fd58006966

import Mathlib
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalProductMultiplicity
import Definitions.hex_ef.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabLeBlockTri

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HcIrr
open Formalism.IrreducibleCountingLemmas.TYPES Formalism.L2.DIV
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {r s : ℕ}
variable (b : Fin r → Fin s) (lam : ∀ c : Fin s, FDRep ℂ (GL {i // b i = c} K))
namespace GlobalTheory.HcIrr
theorem _root_.solution (p : blockTri (κ := K) (natBlocks b)) :
    leviTensor b lam p = PiTensorProduct.map (fun c =>
      (lam c).ρ (levi K b c (Subgroup.inclusion (blockTri_le_parab b) p))) := rfl
end GlobalTheory.HcIrr
