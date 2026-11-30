-- Prove2me | solution 1 for Nikodym.LowerBound.lineRes_reparam
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:41:15.669289+00:00
-- url     : https://prove2.me/submissions/efd2f56f-8e1a-4170-afdd-a38685dc05ce

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)
namespace Nikodym.LowerBound
theorem _root_.solution (a c : K) (f : MvPolynomial (Fin d) K) :
    lineRes (b + a • v) (c • v) f =
      (lineRes b v f).comp (Polynomial.C a + Polynomial.C c * Polynomial.X) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq, Polynomial.add_comp]
  | mul_X p i hp =>
    simp only [map_mul, hp, lineRes_X, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.C_comp,
      Polynomial.X_comp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add]
    ring
end Nikodym.LowerBound
