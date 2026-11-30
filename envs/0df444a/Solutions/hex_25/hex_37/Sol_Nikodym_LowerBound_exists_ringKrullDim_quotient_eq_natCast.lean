-- Prove2me | solution 1 for Nikodym.LowerBound.exists_ringKrullDim_quotient_eq_natCast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:37:53.829131+00:00
-- url     : https://prove2.me/submissions/bc2bcc02-6935-4bc6-b3cd-8b5dba8d8050

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Theorems.hex_d5.hex_50.Thm_Nikodym_LowerBound_exists_ringKrullDim_eq_natCast

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {d : ℕ} (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
namespace Nikodym.LowerBound
theorem _root_.solution :
    ∃ n : ℕ, ringKrullDim (MvPolynomial (Fin d) K ⧸ I) = n :=
  exists_ringKrullDim_eq_natCast K
end Nikodym.LowerBound
