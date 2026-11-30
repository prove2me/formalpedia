-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.LeviSmoothness.alg.fp_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:37:29.482913+00:00
-- url     : https://prove2.me/submissions/b6e3f3ca-7048-4a60-aa10-9a4e16caba45

import Definitions.hex_db.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_FixK
import Definitions.hex_41.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_ColumnAlgebra_PiColElAdd
import Theorems.hex_61.hex_ea.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_fp_comm
import Theorems.hex_2b.hex_ee.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_fp_shift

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
theorem _root_.solution (ξ : Fin (m + 1) → k) {A : AddSubgroup (Fin (m + 1) → k)} {x : V}
    {p : AddSubgroup (Fin (m + 1) → k) × Finset (Fin (m + 1) → k)} (hp : AvgData ψ h π ξ A x p)
    {y : Fin (m + 1) → k} (hy : y ∈ A) :
    π (colEl k m N h y) (fp ψ h π ξ p x) = ((ψ (ξ ⬝ᵥ y) : Circle) : ℂ) • fp ψ h π ξ p x := by
  rw [fp_comm]
  exact fp_shift ξ p hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 x hp.2.2.1 hy
end PositivityTheory.RgUd.Form.LeviSmoothness.alg
