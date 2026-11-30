-- Prove2me | solution 1 for GlobalTheory.KZ.BettiB.mem_gam_of_mem_gamma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:49:17.014374+00:00
-- url     : https://prove2.me/submissions/34a92f86-e42b-45a7-89c7-cbfba9656abf

import Mathlib
import Definitions.hex_91.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HsCodiscreteNeBot
import Definitions.hex_51.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerRootMem
import Definitions.hex_96.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqZeroOfBettiKummerRelationPadicZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.BettiB
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.BettiB
namespace GlobalTheory.KZ.BettiB
theorem _root_.solution {N l : ℕ} {δ : SL(2, ℤ)} (hN : δ ∈ CongruenceSubgroup.Gamma N)
    (hl : δ ∈ CongruenceSubgroup.Gamma l) : δ ∈ Gam N l := by
  rw [CongruenceSubgroup.Gamma_mem] at hN hl
  refine ⟨?_, ?_⟩
  · exact (CongruenceSubgroup.Gamma1_mem N δ).2 ⟨hN.1, hN.2.2.2, hN.2.2.1⟩
  · exact CongruenceSubgroup.Gamma0_mem.2 hl.2.2.1
end GlobalTheory.KZ.BettiB
