-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.LeviSmoothness.alg.avg_eq_fp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:51:26.382666+00:00
-- url     : https://prove2.me/submissions/3934559d-6375-472b-946f-ff4414fa9e17

import Definitions.hex_db.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_FixK
import Definitions.hex_41.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_ColumnAlgebra_PiColElAdd
import Theorems.hex_ae.hex_2d.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_card_pos
import Theorems.hex_42.hex_69.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_fp_eigen
import Theorems.hex_02.hex_71.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_fp_of_eigen
import Theorems.hex_c0.hex_c0.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_fp_fp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.LeviSmoothness PositivityTheory.RgUd.Form.LeviSmoothness.alg
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing PositivityTheory.RgUd.Form.LeviSmoothness
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (ψ : AddChar k Circle) {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GL (Fin N) k) V)
variable {ψ h π}
namespace PositivityTheory.RgUd.Form.LeviSmoothness.alg
theorem _root_.solution (ξ : Fin (m + 1) → k) {A : AddSubgroup (Fin (m + 1) → k)} {v : V}
    {p : AddSubgroup (Fin (m + 1) → k) × Finset (Fin (m + 1) → k)} (hp : AvgData ψ h π ξ A v p) :
    avg ψ h π ξ A v = fp ψ h π ξ p v := by
  have hd : ∃ p, AvgData ψ h π ξ A v p := ⟨p, hp⟩
  have hp0 := hd.choose_spec
  have e : avg ψ h π ξ A v = fp ψ h π ξ hd.choose v := by
    unfold avg; rw [dif_pos hd]; rfl
  rw [e]
  have h1 : fp ψ h π ξ hd.choose (fp ψ h π ξ p v) = fp ψ h π ξ p v :=
    fp_of_eigen ξ hd.choose hp0.2.2.2.2.1 (card_pos hp0) _ fun a ha => fp_eigen ξ hp ha
  have h2 : fp ψ h π ξ hd.choose (fp ψ h π ξ p v) = fp ψ h π ξ hd.choose v :=
    fp_fp ξ p hd.choose hp.2.2.2.2.1 (card_pos hp) hp0.2.2.2.1 hp0.2.2.2.2.1 hp0.2.2.2.2.2 v hp0.2.2.1
  rw [← h2, h1]
end PositivityTheory.RgUd.Form.LeviSmoothness.alg
