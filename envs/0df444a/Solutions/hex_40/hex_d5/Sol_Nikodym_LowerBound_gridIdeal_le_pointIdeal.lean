-- Prove2me | solution 1 for Nikodym.LowerBound.gridIdeal_le_pointIdeal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:42:02.312956+00:00
-- url     : https://prove2.me/submissions/610e6157-0352-4313-85d6-1c21831b9271

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
import Theorems.hex_e3.hex_da.Thm_Nikodym_LowerBound_Z_grid_mem_pointIdeal


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
namespace Nikodym.LowerBound
theorem _root_.solution (x : Fin d → F) :
    gridIdeal (fun _ ↦ gridPoly F K) ≤ pointIdeal (fun i ↦ algebraMap F K (x i)) := by
  rw [gridIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact Z_grid_mem_pointIdeal x i
end Nikodym.LowerBound
