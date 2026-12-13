-- Prove2me | solution 2 for Nikodym.LowerBound.jetsLinearMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:10.767959+00:00
-- url     : https://prove2.me/submissions/f67b17c1-f819-4151-ba7f-7a2122affbc4

import Mathlib
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {ι : Type*} (I : Ideal (MvPolynomial (Fin d) K)) (x : ι → Fin d → K) (r : ℕ)
theorem solution (f : MvPolynomial (Fin d) K) (i : ι) :
    jetsLinearMap I x r f i = Ideal.Quotient.mk (jetIdeal I (x i) r) f := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold jetsLinearMap; try unfold Ideal.Quotient.mk; try unfold jetIdeal; first | rfl | simp_all | ring | omega | grind | aesop)
