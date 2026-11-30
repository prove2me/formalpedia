-- Prove2me | solution 1 for Nikodym.LowerBound.tangentIdeal_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:24:25.895325+00:00
-- url     : https://prove2.me/submissions/7a1279e6-f2d3-4b54-9eb1-d76c45c35a40

import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
import Theorems.hex_d8.hex_0e.Thm_Nikodym_LowerBound_mem_tangentIdeal_iff
import Theorems.hex_30.hex_be.Thm_Nikodym_LowerBound_idealOfVars_ne_top


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
open scoped Pointwise
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K))
variable {I}
namespace Nikodym.LowerBound
theorem _root_.solution (hI : I ≤ idealOfVars (Fin d) K) : tangentIdeal I ≠ ⊤ := by
  intro h
  have h1 : (1 : MvPolynomial (Fin d) K) ∈ tangentIdeal I := (Ideal.eq_top_iff_one _).mp h
  rw [mem_tangentIdeal_iff I (isHomogeneous_one _ _), zero_add, pow_one,
    sup_eq_right.mpr hI] at h1
  exact idealOfVars_ne_top ((Ideal.eq_top_iff_one _).mpr h1)
end Nikodym.LowerBound
