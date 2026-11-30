-- Prove2me | solution 1 for PalomarSnapshot.gamma_shift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:13:47.852854+00:00
-- url     : https://prove2.me/submissions/c7504a15-dd45-49ca-adde-772fbd4da7ec

import Definitions.hex_e2.hex_25.Def_Pochhammer
import Definitions.hex_fd.hex_23.Def_SeveralComplexVariables
import Definitions.hex_2d.hex_f1.Def_StdSimplexMeasure
import Definitions.hex_d5.hex_75.Def_Dirichlet
import Definitions.hex_1c.hex_bd.Def_Carlson
import Definitions.hex_66.hex_31.Def_PalomarSnapshot_Solution
import Theorems.hex_a2.hex_36.Thm_Complex_one_div_Gamma_eq_ascPochhammer_mul_one_div_Gamma_add_nat


set_option autoImplicit true
open Complex MeasureTheory Set
open scoped Classical Topology Matrix
noncomputable section
open PalomarSnapshot
variable {ι : Type*} [Fintype ι]
namespace PalomarSnapshot
theorem _root_.solution (z : ℂ) (n : ℕ) :
    (Gamma z)⁻¹ = (ascPochhammer ℂ n).eval z * (Gamma (z + n))⁻¹ := by
  exact Complex.one_div_Gamma_eq_ascPochhammer_mul_one_div_Gamma_add_nat z n
end PalomarSnapshot
