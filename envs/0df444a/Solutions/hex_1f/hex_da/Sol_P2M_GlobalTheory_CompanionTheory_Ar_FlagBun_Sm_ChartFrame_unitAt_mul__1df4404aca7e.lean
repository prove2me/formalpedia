-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_ChartFrame_unitAt_mul__1df4404aca7e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:15:21.855981+00:00
-- url     : https://prove2.me/submissions/2e8894c3-2684-4894-bb8d-9c044bf73e11

import Mathlib
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_f8.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedFrameInChart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
open GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.ChartFrame
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.ChartFrame
theorem _root_.solution {p : Cpt ξ} {f g : Ω} (hf : unitAt ξ p f) (hg : unitAt ξ p g) :
    unitAt ξ p (f * g) := by
  unfold GlobalTheory.CompanionTheory.Ar.unitAt at hf hg ⊢
  obtain ⟨hf0, hf1, hf2⟩ := hf
  obtain ⟨hg0, hg1, hg2⟩ := hg
  refine ⟨mul_ne_zero hf0 hg0, mul_mem hf1 hg1, ?_⟩
  rw [mul_inv]
  exact mul_mem hf2 hg2
end GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.ChartFrame
