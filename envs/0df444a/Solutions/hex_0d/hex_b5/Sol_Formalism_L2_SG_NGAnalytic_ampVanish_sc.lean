-- Prove2me | solution 1 for Formalism.L2.SG.NGAnalytic.ampVanish_sc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:02:44.589993+00:00
-- url     : https://prove2.me/submissions/9da467d4-dea7-495e-a46f-b30a1831e45d

import Mathlib
import Definitions.hex_e1.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepHeightOfNormOne
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Theorems.hex_e6.hex_b7.Thm_Formalism_L2_SG_NGAnalytic_J2of_sc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGAnalytic
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} (Y : Full X) (u u' : D.what₂.Word)
namespace Formalism.L2.SG.NGAnalytic
theorem _root_.solution (s : X.B.I.Ginf → NNReal) (hs : ∀ γ, 0 < s γ) (ν : X.B.I.Ginf → Measure X.B.I.Ginf)
    (h : AmpVanish Y u u' ν) : AmpVanish Y u u' (sc s ν) := by
  intro c γ ν' h0
  apply h c γ ν'
  obtain ⟨g, hg⟩ := J2of_sc Y u u' s ν γ
  rw [hg] at h0
  have h1 : (0 : ℝ) < (s g : ℝ) := NNReal.coe_pos.mpr (hs g)
  have hpos : (0 : ℝ) < (s g : ℝ) ^ 2 := pow_pos h1 2
  rcases mul_eq_zero.mp h0 with h2 | h2
  · exact absurd h2 (ne_of_gt hpos)
  · exact h2
end Formalism.L2.SG.NGAnalytic
