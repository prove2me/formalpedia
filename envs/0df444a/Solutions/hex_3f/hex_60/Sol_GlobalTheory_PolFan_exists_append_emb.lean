-- Prove2me | solution 1 for GlobalTheory.PolFan.exists_append_emb
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T10:22:56.096288+00:00
-- url     : https://prove2.me/submissions/814d17ef-d202-466c-85b2-cc4d07256efc

import Mathlib
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_45.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionBarycentreCellNextStage
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.PolFan
theorem _root_.solution {p r b a : ℕ} (eS : Fin p ↪ Fin b) (eT : Fin r ↪ Fin a) :
    ∃ s : Fin (p + r) ↪ Fin (b + a), (∀ k, s (Fin.castAdd r k) = Fin.castAdd a (eS k)) ∧
      ∀ j, s (Fin.natAdd p j) = Fin.natAdd b (eT j) := by
  refine ⟨finSumFinEquiv.symm.toEmbedding.trans ((Function.Embedding.sumMap eS eT).trans finSumFinEquiv.toEmbedding), ?_, ?_⟩ <;> intro k <;> simp
