-- Prove2me | solution 1 for Nikodym.LowerBound.totalDegree_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:28:40.432195+00:00
-- url     : https://prove2.me/submissions/ac4f6594-4cbe-40d0-b255-deaf28b5f0d7

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')
namespace Nikodym.LowerBound
theorem _root_.solution (f : MvPolynomial (Fin d) K) : (ι f).totalDegree = f.totalDegree := by
  rw [totalDegree, totalDegree, support_map_of_injective _ (algebraMap K K').injective]
end Nikodym.LowerBound
