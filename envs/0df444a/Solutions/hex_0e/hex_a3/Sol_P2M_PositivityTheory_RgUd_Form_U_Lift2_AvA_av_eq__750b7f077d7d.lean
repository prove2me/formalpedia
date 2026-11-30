-- Prove2me | solution 1 for P2M_PositivityTheory_RgUd_Form_U_Lift2_AvA_av_eq__750b7f077d7d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:27:04.095868+00:00
-- url     : https://prove2.me/submissions/1fd982a5-9eef-4227-ae76-b38cd8fc5092

import Definitions.hex_b8.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_SumCharEqZero
import Definitions.hex_f9.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_SummandInv
import Theorems.hex_9c.hex_48.Thm_PositivityTheory_RgUd_Form_U_Lift2_AvA_summand_inv
import Theorems.hex_9c.hex_c7.Thm_PositivityTheory_RgUd_Form_U_Lift2_AvA_avg_indep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open scoped Topology
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2 PositivityTheory.RgUd.Form.U.Lift2.AvA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
namespace PositivityTheory.RgUd.Form.U.Lift2.AvA
theorem _root_.solution (φ : AddChar k Circle) (col : (Fin n → k) → V →ₗ[ℂ] V)
    (hca : ∀ x y v, col (x + y) v = col x (col y v))
    (A : AddSubgroup (Fin n → k)) (ξ : Fin n → k) (v : V) (p : AddSubgroup (Fin n → k) × Finset (Fin n → k))
    (hp : AD φ col ξ A v p) :
    av φ col ξ A v = ((p.2.card : ℂ)⁻¹) • ∑ t ∈ p.2, (starRingEnd ℂ ((φ (ξ ⬝ᵥ t) : Circle) : ℂ)) • col t v := by
  have hd : ∃ p, AD φ col ξ A v p := ⟨p, hp⟩
  unfold av
  rw [dif_pos hd]
  obtain ⟨h1, -, h3, h4, h5, h6⟩ := hd.choose_spec
  obtain ⟨g1, -, g3, g4, g5, g6⟩ := hp
  exact avg_indep A _ _ h1 g1 _ _ h5 h6 g5 g6 _ (summand_inv φ col hca ξ v _ h3 h4)
    (summand_inv φ col hca ξ v _ g3 g4)
end PositivityTheory.RgUd.Form.U.Lift2.AvA
