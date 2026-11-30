-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.LeviSmoothness.alg.collapse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:23:34.366727+00:00
-- url     : https://prove2.me/submissions/18a3828e-b2f8-405f-9613-3a5b44a28704

import Definitions.hex_db.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_FixK
import Definitions.hex_41.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_ColumnAlgebra_PiColElAdd
import Theorems.hex_b0.hex_b5.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_conj_mul_psi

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
theorem _root_.solution {X : Type} (T : Finset X) (hT : 0 < T.card) (f : X → Circle) (y : V) :
    ((T.card : ℂ)⁻¹) • ∑ t ∈ T, (starRingEnd ℂ ((f t : Circle) : ℂ)) • (((f t : Circle) : ℂ) • y) = y := by
  have e : ∀ t ∈ T, (starRingEnd ℂ ((f t : Circle) : ℂ)) • (((f t : Circle) : ℂ) • y) = y := fun t _ => by
    rw [smul_smul, conj_mul_psi, one_smul]
  have e2 : ∑ t ∈ T, (starRingEnd ℂ ((f t : Circle) : ℂ)) • (((f t : Circle) : ℂ) • y) = ∑ t ∈ T, y :=
    Finset.sum_congr rfl e
  rw [e2, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ T.card y, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast hT.ne' : (T.card : ℂ) ≠ 0), one_smul]
end PositivityTheory.RgUd.Form.LeviSmoothness.alg
