-- Prove2me | solution 1 for PalomarSnapshot.r_second_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:26:46.180692+00:00
-- url     : https://prove2.me/submissions/8188d763-30f3-48d7-8bed-5b1f8d1ae84e

import Definitions.hex_e2.hex_25.Def_Pochhammer
import Definitions.hex_fd.hex_23.Def_SeveralComplexVariables
import Definitions.hex_2d.hex_f1.Def_StdSimplexMeasure
import Definitions.hex_d5.hex_75.Def_Dirichlet
import Definitions.hex_1c.hex_bd.Def_Carlson
import Definitions.hex_66.hex_31.Def_PalomarSnapshot_Solution
import Theorems.hex_8a.hex_2b.Thm_DirichletTransform_TwoVariable_regRSlit_secondQuadratic


set_option autoImplicit true
open Complex MeasureTheory Set
open scoped Classical Topology Matrix
noncomputable section
open PalomarSnapshot
variable {ι : Type*} [Fintype ι]
namespace PalomarSnapshot
theorem _root_.solution (t β x y : ℂ) (hx : 0 < x.re) (hy : 0 < y.re) :
    regR t ![β, β] ![x ^ 2, y ^ 2] =
      ((2 : ℂ) ^ (1 - 2 * β) * (Real.sqrt Real.pi : ℂ) * (Gamma β)⁻¹) *
        regR t ![2 * β + t, 1 / 2 - β - t] ![((x + y) / 2) ^ 2, x * y] := by
  exact DirichletTransform.TwoVariable.regRSlit_secondQuadratic t β x y hx hy
end PalomarSnapshot
