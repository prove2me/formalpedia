-- Prove2me | solution 1 for GlobalTheory.QLog.Chart.HasPeriod.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:24:21.885405+00:00
-- url     : https://prove2.me/submissions/856293fc-80af-45cd-88af-5183b2680b5c

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Theorems.hex_3d.hex_36.Thm_GlobalTheory_QLog_IsFrame_eq_zero_of_forall_pow_dvd
import Theorems.hex_1e.hex_8d.Thm_Reformulated_AutPerF_eq_zero_of_forall_pow_dvd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries TensorProduct
open GlobalTheory GlobalTheory.QLog
open GlobalTheory.Katz GlobalTheory.PDivGroup GlobalTheory.Sandwich
open GlobalTheory.QLog.Chart
variable {p : ℕ} {O B Q : Type} [CommRing O] [CommRing B] [CommRing Q] {G : PDivGroup p O} {d : ℕ}
  (c : _root_.GlobalTheory.QLog.Chart G d)
variable {c}
namespace GlobalTheory.QLog.Chart
namespace HasPeriod
theorem _root_.solution [Algebra B Q] {θ : B →+* O} (h : IsFrame p Q θ) {t : G.Tate}
    {f : MvPowerSeries (Fin d) Q} {y y' : B} (h1 : c.HasPeriod θ t f y) (h2 : c.HasPeriod θ t f y') :
    y = y' := by
  refine sub_eq_zero.1 (h.eq_zero_of_forall_pow_dvd fun n => ?_)
  choose z hz using fun j => h.surj (t.pt n (c.x n j))
  obtain ⟨q, hq⟩ := h1.1 n z hz
  obtain ⟨b, hb⟩ := h1.2 n z q hz hq
  obtain ⟨b', hb'⟩ := h2.2 n z q hz hq
  exact ⟨b' - b, by linear_combination h.inj (hb.symm.trans hb')⟩
end HasPeriod
end GlobalTheory.QLog.Chart
