-- Prove2me | solution 1 for Nikodym.LowerBound.height_map_eq_ringKrullDim_of_isMaximal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:49:40.899555+00:00
-- url     : https://prove2.me/submissions/482d65ac-2849-4474-918b-bdfe48b3768c

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Theorems.hex_fd.hex_ef.Thm_Nikodym_LowerBound_height_eq_ringKrullDim_of_isMaximal

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {d : ℕ} (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
namespace Nikodym.LowerBound
theorem _root_.solution {𝔪 : Ideal (MvPolynomial (Fin d) K)}
    (h𝔪 : 𝔪.IsMaximal) (hI : I ≤ 𝔪) :
    ((𝔪.map (Ideal.Quotient.mk I)).height : WithBot ℕ∞) =
      ringKrullDim (MvPolynomial (Fin d) K ⧸ I) := by
  haveI := h𝔪
  exact height_eq_ringKrullDim_of_isMaximal K _
    (Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (by rwa [Ideal.mk_ker]))
end Nikodym.LowerBound
