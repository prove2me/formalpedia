-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.LeviSmoothness.alg.fp_of_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:33:30.426429+00:00
-- url     : https://prove2.me/submissions/4fb3f4ff-6607-433b-a87a-a9aff719f3f3

import Definitions.hex_db.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_FixK
import Definitions.hex_41.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_ColumnAlgebra_PiColElAdd
import Theorems.hex_39.hex_a1.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_collapse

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
theorem _root_.solution (ξ : Fin (m + 1) → k) {A : AddSubgroup (Fin (m + 1) → k)}
    (p : AddSubgroup (Fin (m + 1) → k) × Finset (Fin (m + 1) → k)) (hT : ∀ t ∈ p.2, t ∈ A) (hc : 0 < p.2.card)
    (u : V) (hu : ∀ a ∈ A, π (colEl k m N h a) u = ((ψ (ξ ⬝ᵥ a) : Circle) : ℂ) • u) : fp ψ h π ξ p u = u := by
  unfold fp
  rw [Finset.sum_congr rfl fun t ht => by rw [hu t (hT t ht)]]
  exact collapse p.2 hc (fun t => ψ (ξ ⬝ᵥ t)) u
end PositivityTheory.RgUd.Form.LeviSmoothness.alg
