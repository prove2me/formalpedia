-- Prove2me | solution 1 for Formalism.L2.DIV.Test3.example_same_types
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:04:43.948764+00:00
-- url     : https://prove2.me/submissions/16439e0f-69fd-4cb4-a637-2a9c12cc2a04

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
import Theorems.hex_60.hex_a5.Thm_Formalism_L2_DIV_Test3_tD_eigAt
import Theorems.hex_60.hex_f9.Thm_Formalism_L2_DIV_Test3_tD_mem
import Theorems.hex_1b.hex_3d.Thm_Formalism_L2_DIV_Test_example_good_coordinates_top
import Theorems.hex_2a.hex_35.Thm_Formalism_L2_DIV_Test_tB_hasRes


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
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Test3
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Col Formalism.L2.NCov Formalism.L2.DIV Formalism.L2.DIV.Test
namespace Formalism.L2.DIV.Test3
theorem _root_.solution (P : Subgroup G3) : exampleRationalFamily.SameTypes3 P 1 tZs3 := by
  intro j
  have h : Col.eigSum (exampleRationalFamily.LI j exampleRationalFamily.F.μ0).opAll (exampleRationalFamily.IsType3 (exampleRationalFamily.LI j exampleRationalFamily.F.μ0) (exampleRationalFamily.tr3 j)) = ⊤ := by
    apply eq_top_iff.mpr
    exact (eq_top_iff.mp tD_eigAt).trans (eigAt_le_eigSum (op := tD.opAll)
      (C := exampleRationalFamily.IsType3 tD (exampleRationalFamily.tr3 j)) ⟨p1, tD_mem, tB_hasRes, fun _ => rfl⟩)
  rw [h]
  exact le_top.trans_eq (example_good_coordinates_top _).symm
end Formalism.L2.DIV.Test3
