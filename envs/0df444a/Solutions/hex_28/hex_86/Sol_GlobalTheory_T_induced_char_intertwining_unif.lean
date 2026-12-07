-- Prove2me | solution 1 for GlobalTheory.T.induced_char_intertwining_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:29:18.139249+00:00
-- url     : https://prove2.me/submissions/b6253320-ff25-498d-8757-e9302bf22661

import Mathlib
import Definitions.hex_b3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedCharIntertwiningUnif
import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_11.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankSB
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_02.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedCharIntertwiningUnifStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_c8.hex_4b.Thm_GlobalTheory_DetIndScal_factor_through_detInd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThK.MidJac GlobalTheory.CuspBlock
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.BernsteinUnitaryProductIrreducible →
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (a a' : ℕ)
    (ν β : kˣ →* ℂˣ), IsSmoothChar ν → IsUnitaryChar ν → IsSmoothChar β → IsUnitaryChar β →
    ∀ ϖ : kˣ, GlobalTheory.SplitFlip.IsUnif ϖ → ν ϖ ≠ 1 →
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (R : GL (Fin (a + a')) k → W → W)
      (L : (Matrix (Fin a) (Fin (a + a')) k → ℂ) →ₗ[ℂ] W),
      (∀ (g : GL (Fin a) k), ∀ Ψ ∈ GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin (a + a')) k), L (GlobalTheory.SplitFlip.omA ν β g 1 Ψ) = L Ψ) →
      (∀ (h : GL (Fin (a + a')) k), ∀ Ψ ∈ GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin (a + a')) k),
        L (GlobalTheory.SplitFlip.omA ν β 1 h Ψ) = R h (L Ψ)) →
      ∃ T : IndSp (e2 a a') (ofChar (GlobalTheory.ThK.DetProd.twoDet a a' (ν * β) β)) →ₗ[ℂ] W,
        (∀ h y, T (detInd a a' (ν * β) β h y) = R h (T y)) ∧
        ∀ Ψ ∈ GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin (a + a')) k), ∃ y, L Ψ = T y := by
  first | exact @GlobalTheory.DetIndScal.factor_through_detInd | exact GlobalTheory.DetIndScal.factor_through_detInd | (intros; apply GlobalTheory.DetIndScal.factor_through_detInd <;> assumption)
end _root_.GlobalTheory.T
