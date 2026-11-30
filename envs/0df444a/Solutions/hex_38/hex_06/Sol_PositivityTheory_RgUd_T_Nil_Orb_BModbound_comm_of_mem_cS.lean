-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Orb.BModbound.comm_of_mem_cS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:55:37.153741+00:00
-- url     : https://prove2.me/submissions/20673759-e78c-4eb7-a41a-7f173eaa03ef

import Definitions.hex_5e.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_MemK
import Definitions.hex_36.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_DetOfInjectiveEndo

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
open Matrix Module ValuativeRel MeasureTheory GroundTheory.Automorphic.GLnLocal
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.BModbound
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.T.Nil.Orb.BModbound
theorem _root_.solution (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (x : Matrix (Fin n) (Fin n) k)
    (v : Fin n → k) (u : GL (Fin n) k) (h : u.val - 1 ∈ cS Z x v) : u.val * x = x * u.val := by
  have h2 := h.1.2
  rw [sub_mul, mul_sub, one_mul, mul_one] at h2
  exact sub_left_inj.1 h2
end PositivityTheory.RgUd.T.Nil.Orb.BModbound
