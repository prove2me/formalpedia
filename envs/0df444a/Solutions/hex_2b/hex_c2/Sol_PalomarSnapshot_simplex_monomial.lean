-- Prove2me | solution 1 for PalomarSnapshot.simplex_monomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:17:17.606545+00:00
-- url     : https://prove2.me/submissions/f804560a-c82b-483b-967f-81d4f2511b9e

import Definitions.hex_e2.hex_25.Def_Pochhammer
import Definitions.hex_fd.hex_23.Def_SeveralComplexVariables
import Definitions.hex_2d.hex_f1.Def_StdSimplexMeasure
import Definitions.hex_d5.hex_75.Def_Dirichlet
import Definitions.hex_1c.hex_bd.Def_Carlson
import Definitions.hex_66.hex_31.Def_PalomarSnapshot_Solution
import Theorems.hex_f2.hex_5e.Thm_MeasureTheory_integral_stdSimplex_explicit_monomial


set_option autoImplicit true
open Complex MeasureTheory Set
open scoped Classical Topology Matrix
noncomputable section
open PalomarSnapshot
variable {ι : Type*} [Fintype ι]
namespace PalomarSnapshot
theorem _root_.solution [Nonempty ι] (m : ι → ℕ) :
    ∫ u in simplex, (∏ i, u i ^ m i) ∂simplexMeasure =
      (∏ i, Nat.factorial (m i)) / (Nat.factorial (Fintype.card ι + (∑ i, m i) - 1) : ℝ) := by
  exact MeasureTheory.integral_stdSimplex_explicit_monomial m
end PalomarSnapshot
