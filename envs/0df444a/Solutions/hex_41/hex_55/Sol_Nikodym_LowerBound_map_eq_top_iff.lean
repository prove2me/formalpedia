-- Prove2me | solution 1 for Nikodym.LowerBound.map_eq_top_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:38:00.037747+00:00
-- url     : https://prove2.me/submissions/4011a361-a8dd-4c41-b5ba-4d18d49e576c

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Theorems.hex_51.hex_52.Thm_Nikodym_LowerBound_map_injective

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) : I.map ι = ⊤ ↔ I = ⊤ := by
  rw [← Ideal.map_top ι]
  exact map_injective.eq_iff
end Nikodym.LowerBound
