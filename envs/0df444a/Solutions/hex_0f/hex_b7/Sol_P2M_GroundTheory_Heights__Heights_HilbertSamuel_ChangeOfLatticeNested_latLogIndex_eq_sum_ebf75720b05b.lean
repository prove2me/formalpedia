-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLatticeNested_latLogIndex_eq_sum_ebf75720b05b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:14:31.727698+00:00
-- url     : https://prove2.me/submissions/74f2f315-9c8a-47fa-9df9-9462d86aeb58

import Mathlib
import Definitions.hex_6e.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockChainSum
import Definitions.hex_87.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockTop
import Definitions.hex_ab.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLattice
import Definitions.hex_27.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_RelIndexNeZeroOfMulMem
import Definitions.hex_6c.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLatticeNested
import Theorems.hex_ea.hex_19.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLatticeNested_exists_mul_mem_sec_one_066fe1482f6c
import Theorems.hex_61.hex_11.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_sec_mono_63435055d3d0
import Theorems.hex_12.hex_c7.Thm_P2M_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_sec_one__f36437b00131
import Theorems.hex_99.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_log_relIndex_eq_sum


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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChangeOfLatticeNested
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChangeOfLatticeNested
theorem _root_.solution (x : Ix κ → Ω) (B : Matrix (Ix κ) (Ix κ) ℚ)
    (hle : Submodule.span ℤ (Set.range x) ≤ Submodule.span ℤ (Set.range (matAct B x))) (n : ℕ) :
    latLogIndex x (matAct B x) n = ∑ j ∈ Finset.range n, twoBlockStep x (matAct B x) (n - j - 1) j := by
  have h1 : sec ℤ x 1 ≤ sec ℤ (matAct B x) 1 := by
    rw [sec_one', sec_one']
    exact hle
  have one : (sec ℤ (matAct B x) n).toAddSubgroup.relIndex (sec ℤ x n).toAddSubgroup = 1 :=
    AddSubgroup.relIndex_eq_one.2 fun _ h => ChangeOfLattice.sec_mono hle n h
  unfold latLogIndex
  rw [one, Nat.cast_one, Real.log_one, sub_zero, log_relIndex_eq_sum x _ h1 (exists_mul_mem_sec_one x B) n]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  unfold twoBlockStep
  rw [show n - j - 1 + 1 = n - j by omega]
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChangeOfLatticeNested
