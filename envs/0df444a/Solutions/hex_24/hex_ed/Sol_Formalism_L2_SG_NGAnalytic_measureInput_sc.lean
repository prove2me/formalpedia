-- Prove2me | solution 1 for Formalism.L2.SG.NGAnalytic.measureInput_sc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:02:46.662316+00:00
-- url     : https://prove2.me/submissions/37975da4-4fce-4242-b346-2d359f823a8c

import Mathlib
import Definitions.hex_e1.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepHeightOfNormOne
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Theorems.hex_e6.hex_b7.Thm_Formalism_L2_SG_NGAnalytic_J2of_sc
import Theorems.hex_eb.hex_48.Thm_Formalism_L2_SG_NGAnalytic_J2of_nonneg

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
theorem _root_.solution (s : X.B.I.Ginf → NNReal) (ν : X.B.I.Ginf → Measure X.B.I.Ginf) (c : ℝ)
    (hs : ∀ γ, (s γ : ℝ) ^ 2 ≤ c) (ng : PN.Pts D.host.E D.R.rS → ℝ) :
    PN.MeasureInput (Y.tO u u') (NOf2 Y u u' (sc s ν) ν ng) c := by
  intro γ _
  refine ⟨J2of_nonneg Y u u' ν γ, ?_⟩
  obtain ⟨g, hg⟩ := J2of_sc Y u u' s ν γ
  show J2of Y u u' (sc s ν) γ ≤ c * J2of Y u u' ν γ
  rw [hg]
  exact mul_le_mul_of_nonneg_right (hs g) (J2of_nonneg Y u u' ν γ)
end Formalism.L2.SG.NGAnalytic
