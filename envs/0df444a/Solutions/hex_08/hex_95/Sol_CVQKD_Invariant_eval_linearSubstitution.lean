-- Prove2me | solution 1 for CVQKD.Invariant.eval_linearSubstitution
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:45.26964+00:00
-- url     : https://prove2.me/submissions/d4a19a30-9498-4806-8dd3-7ba72d546a46

import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization

noncomputable section

open scoped BigOperators ComplexConjugate
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial Matrix
variable {M : Type*} [Fintype M] [DecidableEq M]
omit [DecidableEq M]

theorem solution (A : Matrix M M ℂ) (x : M → ℂ)
    (p : MvPolynomial M ℂ) :
    eval x (linearSubstitution A p) = eval (A.transpose.mulVec x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp [hp, linearSubstitution_X, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
