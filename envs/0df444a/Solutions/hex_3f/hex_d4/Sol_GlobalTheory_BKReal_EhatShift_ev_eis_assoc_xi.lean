-- Prove2me | solution 1 for GlobalTheory.BKReal.EhatShift.ev_eis_assoc_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:19:39.610046+00:00
-- url     : https://prove2.me/submissions/42d66beb-3b2b-4ec7-a4fc-92e0b60f001d

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdealPowerMembershipDivisible
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_9d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinMulBijectiveShiftsFiltrationV
import Theorems.hex_13.hex_5e.Thm_GlobalTheory_BKReal_PiSys_span_ev_eis
import Theorems.hex_13.hex_1c.Thm_GlobalTheory_MemLoc_ker_theta_eq_span_xi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.BKReal GlobalTheory.BKReal.EhatShift
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.BKReal.EhatShift
theorem _root_.solution {a e : ℕ} [NeZero a] [NeZero e] (ϖ : PiSys l e) {ε : Per.Fl l} (hE : GlobalTheory.MemLoc.IsEps ε) :
    (∃ c : Per.Ainf l, c * GlobalTheory.MemLoc.xi ε = ϖ.ev a (eis l a e)) ∧
      ∃ c' : Per.Ainf l, c' * ϖ.ev a (eis l a e) = GlobalTheory.MemLoc.xi ε := by
  have hsp := (ϖ.span_ev_eis a).trans (GlobalTheory.MemLoc.ker_theta_eq_span_xi hE)
  refine ⟨Ideal.mem_span_singleton'.1 ?_, Ideal.mem_span_singleton'.1 ?_⟩
  · rw [← hsp]; exact Ideal.mem_span_singleton_self _
  · rw [hsp]; exact Ideal.mem_span_singleton_self _
end GlobalTheory.BKReal.EhatShift
