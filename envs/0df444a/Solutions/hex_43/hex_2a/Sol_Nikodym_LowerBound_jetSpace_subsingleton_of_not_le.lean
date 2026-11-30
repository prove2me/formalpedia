-- Prove2me | solution 1 for Nikodym.LowerBound.jetSpace_subsingleton_of_not_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:39:59.397898+00:00
-- url     : https://prove2.me/submissions/3bae07c9-57e7-41e6-bedf-f77966532979

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Theorems.hex_97.hex_9b.Thm_Nikodym_LowerBound_jetIdeal_eq_top_of_not_le

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K) (r : ℕ)
namespace Nikodym.LowerBound
theorem _root_.solution {I : Ideal (MvPolynomial (Fin d) K)} {x : Fin d → K}
    (h : ¬ I ≤ pointIdeal x) (r : ℕ) : Subsingleton (JetSpace I x r) :=
  Ideal.Quotient.subsingleton_iff.mpr (jetIdeal_eq_top_of_not_le h r)
end Nikodym.LowerBound
