-- Prove2me | solution 1 for GlobalTheory.EdgeLoc.ev_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:31:36.321153+00:00
-- url     : https://prove2.me/submissions/670099d9-98c9-4070-9c96-1d7c6d81bc6e

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_26.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPow
import Definitions.hex_2b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupKummerDlogModPrimePowLevelLStatement
import Definitions.hex_12.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricLevelH1CoboundaryStatement
import Definitions.hex_f9.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeClassCupProductGeometricStatement
import Definitions.hex_99.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCocycleValueExpansionEqLogDerivSmulStatement
import Definitions.hex_b1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GnFixZeta
import Theorems.hex_c6.hex_fa.Thm_GlobalTheory_EdgeLoc_reb_int
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.EdgeLoc
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.EdgeLoc
theorem _root_.solution {T : Tower p Ω} {L : ℕ} {ψ : O0 p →+* Ω} (hψ : IsReb T L ψ) {c : ℤ → Ω} {x x' : Ω}
    (h : Ev ψ c x x') : IsInt p x ∧ IsInt p x' := by
  obtain ⟨d, e, a, he, -, rfl, rfl⟩ := h
  exact ⟨(integralClosure (O0 p) Ω).sum_mem fun t _ => (he t).1.mul (reb_int hψ _),
    (integralClosure (O0 p) Ω).sum_mem fun t _ => (he t).1.mul (reb_int hψ _)⟩
end GlobalTheory.EdgeLoc
