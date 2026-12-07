-- Prove2me | solution 2 for PositivityTheory.RgUd.Form.U.Lift2.AvA.mulVec_ginv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:35:08.626503+00:00
-- url     : https://prove2.me/submissions/8238fbf7-b270-40d2-b302-78e5d5f3de6c

import Definitions.hex_b8.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_SumCharEqZero
import Definitions.hex_f9.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_SummandInv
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
theorem solution (g : GL (Fin n) k) (x : Fin n → k) :
    ((g : Matrix (Fin n) (Fin n) k)) *ᵥ (((g⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) *ᵥ x) = x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
