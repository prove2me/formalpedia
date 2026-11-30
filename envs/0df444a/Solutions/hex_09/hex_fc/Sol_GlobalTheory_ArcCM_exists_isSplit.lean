-- Prove2me | solution 1 for GlobalTheory.ArcCM.exists_isSplit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:24:58.412031+00:00
-- url     : https://prove2.me/submissions/e6f41b35-222b-4dea-b7ce-94ab2e07d3bc

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_c8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsSplit
import Theorems.hex_a9.hex_11.Thm_GlobalTheory_ArcCM_Split_isSplit_liftPt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcCM
open AlgebraicGeometry CategoryTheory MonObj ReciprocityTheory.ChartRestriction.G
namespace GlobalTheory.ArcCM
theorem _root_.solution : Known → ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (D₀ : Out.DegPre R) (n : ℕ),
    0 < n → (∀ y, D₀.c y ^ n = 1) → ∃ sB, IsSplit D₀ n sB :=
  fun _ _ _ _ _ _ _ _ hc => ⟨_, Split.isSplit_liftPt hc⟩
end GlobalTheory.ArcCM
