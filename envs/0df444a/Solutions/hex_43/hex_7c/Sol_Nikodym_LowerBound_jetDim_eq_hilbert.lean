-- Prove2me | solution 1 for Nikodym.LowerBound.jetDim_eq_hilbert
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:22:02.612192+00:00
-- url     : https://prove2.me/submissions/9816e550-8d83-4fc0-8f70-29e07b577cbc

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Theorems.hex_9b.hex_55.Thm_Nikodym_LowerBound_restrictionSpace_eq_top_of_pointIdeal_pow_le
import Theorems.hex_ff.hex_d9.Thm_Nikodym_LowerBound_pointIdeal_pow_le_jetIdeal


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K) {r : ℕ}
    (_hr : 1 ≤ r) : jetDim I x r = hilbert (jetIdeal I x r) (r - 1) := by
  rw [jetDim, hilbert,
    restrictionSpace_eq_top_of_pointIdeal_pow_le (pointIdeal_pow_le_jetIdeal I x r), finrank_top]
end Nikodym.LowerBound
