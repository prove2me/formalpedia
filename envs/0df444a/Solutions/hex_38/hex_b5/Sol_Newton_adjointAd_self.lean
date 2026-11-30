-- Prove2me | solution 1 for Newton.adjointAd.self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T00:43:47.5458+00:00
-- url     : https://prove2.me/submissions/4e65249e-3dec-4a59-bdf5-7b9923bc12f8

import Definitions.hex_5b.hex_3c.Def_Newton_Gauge_LieAlgebra
import Definitions.hex_f2.hex_7d.Def_Newton_Gauge_StructureConstants
import Theorems.hex_f3.hex_d4.Thm_Newton_adjointAd_zero
import Theorems.hex_76.hex_29.Thm_Newton_adjointAd_zero_left
import Theorems.hex_5d.hex_f1.Thm_Newton_SuNAlgebra_lie_matrix
attribute [local simp] Newton.SuNAlgebra.lie_matrix


attribute [local simp] Newton.adjointAd.zero
attribute [local simp] Newton.adjointAd.zero_left

set_option autoImplicit false
open Matrix
open Newton
variable {N : ℕ}
open Newton.adjointAd
namespace Newton.adjointAd
theorem _root_.solution (A : SuNAlgebra N) : adjointAd A A = 0 := by
  simp only [adjointAd]
  exact lie_self A
end Newton.adjointAd
