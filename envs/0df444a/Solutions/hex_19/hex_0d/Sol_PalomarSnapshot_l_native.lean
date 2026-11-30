-- Prove2me | solution 1 for PalomarSnapshot.l_native
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:28:03.808241+00:00
-- url     : https://prove2.me/submissions/ff2dca12-9b72-49ce-a97f-c5822d5fc19b

import Definitions.hex_e2.hex_25.Def_Pochhammer
import Definitions.hex_fd.hex_23.Def_SeveralComplexVariables
import Definitions.hex_2d.hex_f1.Def_StdSimplexMeasure
import Definitions.hex_d5.hex_75.Def_Dirichlet
import Definitions.hex_1c.hex_bd.Def_Carlson
import Definitions.hex_66.hex_31.Def_PalomarSnapshot_Solution
import Theorems.hex_c6.hex_fd.Thm_DirichletTransform_regCarlsonLSlit_eq_integral_of_convexHull


set_option autoImplicit true
open Complex MeasureTheory Set
open scoped Classical Topology Matrix
noncomputable section
open PalomarSnapshot
variable {ι : Type*} [Fintype ι]
namespace PalomarSnapshot
theorem _root_.solution (t : ℂ) {b z : ι → ℂ} (hb : ∀ i, 0 < (b i).re)
    (hz : convexHull ℝ (Set.range z) ⊆ slitPlane) :
    regL t b z = average b z (fun w => w ^ t * log w) := by
  exact DirichletTransform.regCarlsonLSlit_eq_integral_of_convexHull t hb hz
end PalomarSnapshot
