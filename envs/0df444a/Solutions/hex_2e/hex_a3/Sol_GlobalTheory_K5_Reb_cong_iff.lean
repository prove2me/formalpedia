-- Prove2me | solution 1 for GlobalTheory.K5.Reb.cong_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:29:14.56408+00:00
-- url     : https://prove2.me/submissions/4a7efc34-0dc2-4c11-8695-7980af48f128

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_2a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCocycleTwistedCoboundaryStatement
import Definitions.hex_37.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameterStatement
import Definitions.hex_db.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricLevelH1Coboundary
import Theorems.hex_a5.hex_bc.Thm_GlobalTheory_K5_Reb_isInt_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois Polynomial
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Reb
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
variable {T : GlobalTheory.K5.Tower p Ω} {L : ℕ} {ψ : O0 p →+* Ω}
namespace GlobalTheory.K5.Reb
theorem _root_.solution (hψ : IsReb T L ψ) (k : ℕ) (x y : Ω) :
    @Cong p _ (RebT Ω ψ) _ _ k x y ↔ Cong p k x y := by
  constructor
  · rintro ⟨z, hz, e⟩
    exact ⟨z, (isInt_iff hψ z).1 hz, e⟩
  · rintro ⟨z, hz, e⟩
    exact ⟨z, (isInt_iff hψ z).2 hz, e⟩
end GlobalTheory.K5.Reb
