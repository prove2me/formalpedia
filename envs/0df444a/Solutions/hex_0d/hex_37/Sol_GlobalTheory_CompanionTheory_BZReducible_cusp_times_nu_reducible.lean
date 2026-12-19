-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZReducible.cusp_times_nu_reducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T09:52:24.408481+00:00
-- url     : https://prove2.me/submissions/9a91458d-bc6e-4387-8d9d-8316d586417e

import Mathlib
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_07.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FalseOfOpenParts
import Definitions.hex_0e.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentLengthTwoReducible
import Theorems.hex_67.hex_25.Thm_GlobalTheory_CompanionTheory_BZShell_red_cusp_nu
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZReducible
namespace GlobalTheory.CompanionTheory.BZReducible
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (d : ℕ), 0 < d →
    ∀ σ : IrrRep (GL (Fin d) k), IsCuspidal σ.ρ →
      ¬ (multiProd (GlobalTheory.Published.consecBlocks 2 d) (segTerm σ.ρ 2)).IsIrreducible :=
  fun k _ _ _ _ d hd σ hσ => GlobalTheory.CompanionTheory.BZShell.red_cusp_nu k d hd σ hσ
end GlobalTheory.CompanionTheory.BZReducible
