-- Prove2me | solution 3 for Nikodym.LowerBound.affineHilbertPoly_eq_evPoly
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:46:41.036506+00:00
-- url     : https://prove2.me/submissions/5fd2758b-0465-4612-a04e-82f68d6f84c0

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
theorem solution (I : Ideal (MvPolynomial (Fin d) K)) :
    affineHilbertPoly I = evPoly (hilbert I) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold affineHilbertPoly; try unfold evPoly; first | rfl | omega | ring | norm_num | simp_all | grind)
