-- Prove2me | solution 1 for GlobalTheory.T.normOp_eq_smap_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:28:19.739073+00:00
-- url     : https://prove2.me/submissions/9ed14a0a-d786-47c1-8df3-b8a877440ae5

import Mathlib
import Definitions.hex_fc.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormOpFrob
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_34.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormOpFrobStatement
import Theorems.hex_70.hex_38.Thm_GlobalTheory_Col_normOp_frob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (p : ℕ) [hp : Fact p.Prime] (σ : R ≃+* R), FrobLift R p σ → ∀ h : PowerSeries R, ∃ r : PowerSeries R, normOp p h = smap σ h + (p : PowerSeries R) * r := by
  first | exact @GlobalTheory.Col.normOp_frob | exact GlobalTheory.Col.normOp_frob | (intros; apply GlobalTheory.Col.normOp_frob <;> assumption)
end _root_.GlobalTheory.T
