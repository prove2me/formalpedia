-- Prove2me | solution 1 for Nikodym.LowerBound.Z_mem_gridIdeal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:56:24.81936+00:00
-- url     : https://prove2.me/submissions/1df2fcb1-52bc-44d5-ab3a-cd34f07bb51e

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (g : Fin d → Polynomial K) (i : Fin d) : Z g i ∈ gridIdeal g :=
  Ideal.subset_span ⟨i, rfl⟩
end Nikodym.LowerBound
