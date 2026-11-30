-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.counting_hypotheses_of_hyps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:25:43.33859+00:00
-- url     : https://prove2.me/submissions/b2093776-01ac-4088-86c0-3e95dc8e0118

import Definitions.hex_28.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_FramesOf
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_4a.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_GainBoundAt
import Theorems.hex_8a.hex_88.Thm_Formalism_MainNotions_Pf14_hyps_basic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
namespace Formalism.MainNotions.Pf14
theorem _root_.solution {C : ℝ} (hC : 1 ≤ C) {p n' m r : ℕ} {TT : Finset (Fin n')} {L₁ L₂ : ℕ} {de h x : ℝ}
    {lam0 : Fin n' → Fin (m + 1) → ℤ} {aT bT : Fin n' → ℤ} {a Y : ℝ} {cpp c0 Dp cStar : ℕ}
    (H : Hyps C p n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar) (Ns : ℕ)
    (hNs1 : Ns ≤ orbitWindowCount r de h x) (hNs2 : Ns ≤ 2 * TT.card) :
    Formalism.CountingSumsFrames.HypII C p r TT.card (orbitWindowCount r de h x) Ns 1 (m + 1) n' L₁ (goodG' r de h x) Y a c0 cpp Dp cStar := by
  have hB := hyps_basic hC H
  obtain ⟨hp, hr, hOrb, hNsq, hW, hrY, hLa, hNm, hL1, hDp, hcS, ha⟩ := H
  have hz : ((L₁ : ℤ) - 1) = ((L₁ - 1 : ℕ) : ℤ) := by
    have := hB.one_le_depth_alt
    omega
  rw [hz, zpow_natCast] at hL1
  unfold Formalism.CountingSumsFrames.HypII
  exact ⟨hp, hr, hB.rank_le_level, hNsq, hrY, hLa, by omega, hL1, hDp, hcS, ha, hB.one_le_depth_alt, hB.depth_le_good_exponent, hNs1, hNs2,
    le_rfl, by rw [one_mul]; exact hB.r_le_N⟩
end Formalism.MainNotions.Pf14
