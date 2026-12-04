-- Prove2me | solution 1 for Formalism.L2.DIV.LiftTest.reg_ha
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:02:41.625154+00:00
-- url     : https://prove2.me/submissions/13f34917-5403-4cc9-9c5e-451443666e57

import Mathlib
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_33.hex_5b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_CommutingTwist
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Theorems.hex_c8.hex_14.Thm_Formalism_L2_DIV_LiftTest_reg_avg
import Theorems.hex_9a.hex_eb.Thm_Formalism_L2_DIV_LiftTest_reg_mem_nab
import Theorems.hex_53.hex_2e.Thm_Formalism_L2_DIV_LiftTest_card_ne
import Theorems.hex_f5.hex_f2.Thm_Formalism_DivisionValues_exponent_index_lattice_card_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.LiftTest
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Col Formalism.L2.DIV.Test
variable (G : Type) [Group G] [Fintype G]
namespace Formalism.L2.DIV.LiftTest
theorem _root_.solution (y : Fin ((regCSD ℚ G).lvlDim (regAct ℚ G) ⊥ 1) → ℚ)
    (hy : y ∈ (regCSD ℚ G).lvlNab (regAct ℚ G) ⊥ 1) :
    ((Fintype.card G : ℕ) : ℚ) • (regE G).mulVec (((regCSD ℚ G).lvlE (regAct ℚ G) ⊥ 1).mulVec y) ∈
      (regCSD ℚ G).nabLat := by
  have hy' : ((regCSD ℚ G).lvlE (regAct ℚ G) ⊥ 1).mulVec y ∈ (regCSD ℚ G).nabLat := hy
  rw [reg_mem_nab] at hy' ⊢
  intro c
  rw [map_smul]
  show ((Fintype.card G : ℕ) : ℚ) * ((regCSD ℚ G).I ((regE G).mulVec _) : G → ℚ) c ∈ _
  rw [reg_avg, ← mul_assoc, mul_inv_cancel₀ (card_ne G), one_mul]
  exact Submodule.sum_mem _ fun g _ => hy' g
end Formalism.L2.DIV.LiftTest
