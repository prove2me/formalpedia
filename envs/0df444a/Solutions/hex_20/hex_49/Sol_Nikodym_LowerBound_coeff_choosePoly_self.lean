-- Prove2me | solution 1 for Nikodym.LowerBound.coeff_choosePoly_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:38:46.462739+00:00
-- url     : https://prove2.me/submissions/82ec4a3d-79e7-4394-b3e2-66baaf39f8e9

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Theorems.hex_e4.hex_f6.Thm_Nikodym_LowerBound_leadingCoeff_choosePoly
import Theorems.hex_09.hex_12.Thm_Nikodym_LowerBound_natDegree_choosePoly


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (k : ℕ) : (choosePoly k).coeff k = (k.factorial : ℚ)⁻¹ := by
  have h := leadingCoeff_choosePoly k
  rwa [leadingCoeff, natDegree_choosePoly] at h
end Nikodym.LowerBound
