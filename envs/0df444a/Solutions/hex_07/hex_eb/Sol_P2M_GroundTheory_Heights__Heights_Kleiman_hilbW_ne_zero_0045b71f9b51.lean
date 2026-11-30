-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_hilbW_ne_zero_0045b71f9b51
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T08:22:33.229213+00:00
-- url     : https://prove2.me/submissions/00926496-f4bb-4b08-820f-283b4eed208d

import Mathlib
import Definitions.hex_14.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropHilbWSt
import Definitions.hex_70.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsStepTwo
import Definitions.hex_f9.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_InterNumRestrictSt
import Definitions.hex_a2.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleEmbedSectionsSt
import Definitions.hex_ec.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleEmbedNumbersSt
import Definitions.hex_30.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechH0SectionsHypothesesLine
import Definitions.hex_c7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_InterNumPointSt
import Definitions.hex_6f.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropHilbW
import Theorems.hex_fd.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_hilbW_X_mem_primeOf_2a2bd2d723a9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u w
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.Kleiman
theorem _root_.solution {x : Fin (N + 1) → Ω} {pp : Ideal (Poly S N)} {e : ℕ} (h : IsSubvar x pp e) :
    x ≠ 0 := by
  obtain ⟨i, hi⟩ := h.relevant
  intro hx
  exact hi (h.le (hilbW_X_mem_primeOf x (by rw [hx, Pi.zero_apply])))
end GroundTheory.Heights₂.Heights.Kleiman
