-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Desc.SLF.centralizer_le_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:12:10.987916+00:00
-- url     : https://prove2.me/submissions/dc6411e7-2c74-4b8a-8c17-628552d5226c

import Definitions.hex_d5.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_ExistsConjEqSemisimple
import Definitions.hex_43.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_IsUnimodOfEquiv
import Definitions.hex_0c.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_SemisimpleAdjoint_IsSemisimpleOfMem
import Definitions.hex_24.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_Pieces
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.SLF
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.T.Desc.SLF
theorem _root_.solution {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)} {s x : Matrix (Fin n) (Fin n) k}
    (hx : ∀ a ∈ Z, a * x = x * a) (hs : s * x = x * s) :
    adj Z s ≤ Subalgebra.centralizer k ({x} : Set (Matrix (Fin n) (Fin n) k)) := by
  apply Algebra.adjoin_le
  intro a ha
  rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  subst hy
  rcases Set.mem_insert_iff.mp ha with rfl | ha
  · exact hs.symm
  · exact (hx a ha).symm
end PositivityTheory.RgUd.T.Desc.SLF
