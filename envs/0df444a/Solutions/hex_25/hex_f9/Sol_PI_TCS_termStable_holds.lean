-- Prove2me | solution 1 for PI.TCS.termStable_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:02:41.073829+00:00
-- url     : https://prove2.me/submissions/ed0c2b40-1c75-4341-afec-8afc6a805ad9

import Mathlib
import Definitions.hex_be.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_AdmissibleStableUnderFrameChange
import Definitions.hex_83.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_MemSpanImageEquiv
import Definitions.hex_e1.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_TermStableHolds
import Theorems.hex_3e.hex_1b.Thm_PI_TCS_frameOK_tr
import Theorems.hex_57.hex_75.Thm_PI_TCS_admissible_stable_under_frame_change
import Theorems.hex_12.hex_b4.Thm_PI_TCS_frame_castSucc
import Theorems.hex_c5.hex_77.Thm_PI_TCS_frame_last
import Theorems.hex_9b.hex_1a.Thm_PI_TCS_isLift_tr
import Theorems.hex_e0.hex_b8.Thm_PI_TCS_tr_of_gmap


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
open PI PI.TCS
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.TCS
theorem _root_.solution (D : D7) (u u' : D.what₂.Word) : TermStable D u u' := by
  intro F0 Λ hΛ x F₂ hDC
  obtain ⟨hxl, hxa, hxf⟩ := x.2
  obtain ⟨n, hn, m, hm, hfr, hzt⟩ := hDC
  obtain ⟨_, ⟨_, _, hFl, hFc⟩, _⟩ := hΛ
  have hΛn : Tr n Λ Λ := tr_of_gmap hn.1.2
  have hΛm : Tr m Λ Λ := tr_of_gmap hm.1.2
  have hΛγ : Tr (m.trans n) Λ Λ := by
    intro v
    rw [LinearEquiv.symm_trans_apply, ← hΛm, ← hΛn]
  have hn1 : ∀ a b, (VS D).hT (n a) (n b) = (VS D).hT a b := hn.1.1
  have hm1 : ∀ a b, (VS D).hT (m a) (m b) = (VS D).hT a b := hm.1.1
  have hiso : ∀ a b, (VS D).hT ((m.trans n) a) ((m.trans n) b) = (VS D).hT a b := by
    intro a b
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hn1, hm1]
  have he : ∀ k, F₂.fl.e k = (m.trans n) (x.1.fl.e k) := by
    intro k
    have := hfr k.castSucc
    rwa [frame_castSucc, frame_castSucc] at this
  have hz : F₂.fl.z = (m.trans n) x.1.fl.z := by
    have := hfr (Fin.last _)
    rwa [frame_last, frame_last] at this
  exact ⟨isLift_tr Λ hΛγ hz hzt hxl,
    admissible_stable_under_frame_change Λ (gS D) (lf D F0) x.1 F₂ hFl.1 hFc hxl.1 hxf.1 hxa n hn m hm hfr,
    frameOK_tr D Λ hΛγ he hz hiso hxf⟩
end PI.TCS
