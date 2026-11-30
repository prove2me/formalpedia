-- Prove2me | solution 1 for Nikodym.LowerBound.finite_minimalPrimes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:38:48.793519+00:00
-- url     : https://prove2.me/submissions/6f325e0f-ab7c-4265-b955-d59bffffc61a

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {d : ℕ} (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
omit [I.IsPrime]
namespace Nikodym.LowerBound
theorem _root_.solution : I.minimalPrimes.Finite :=
  Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
end Nikodym.LowerBound
