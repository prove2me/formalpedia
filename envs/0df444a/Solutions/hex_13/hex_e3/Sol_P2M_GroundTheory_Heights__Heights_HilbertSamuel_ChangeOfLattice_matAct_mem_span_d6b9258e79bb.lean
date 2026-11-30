-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matAct_mem_span_d6b9258e79bb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:09:16.990054+00:00
-- url     : https://prove2.me/submissions/06e68f73-dcd2-43ff-b77e-bf3e3d9f345f

import Mathlib
import Definitions.hex_4a.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNestedLattice
import Definitions.hex_ab.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChangeOfLattice
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type} [Fintype J]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChangeOfLattice
theorem _root_.solution {A : Matrix J J ℚ} (hA : ∀ i j, ∃ k : ℤ, A i j = k) (x : J → Ω) (i : J) :
    matAct A x i ∈ Submodule.span ℤ (Set.range x) := by
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨k, hk⟩ := hA i j
  rw [hk, Rat.cast_intCast, ← zsmul_eq_mul]
  exact Submodule.smul_mem _ k (Submodule.subset_span ⟨j, rfl⟩)
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChangeOfLattice
