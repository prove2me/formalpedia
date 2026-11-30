-- Prove2me | solution 1 for Nikodym.LowerBound.jetDim_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:31:07.095889+00:00
-- url     : https://prove2.me/submissions/ed039703-1221-44d5-937b-73066b2fe4c5

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Theorems.hex_97.hex_f3.Thm_Nikodym_LowerBound_hilbert_map
import Theorems.hex_e0.hex_c7.Thm_Nikodym_LowerBound_map_jetIdeal
import Theorems.hex_43.hex_7c.Thm_Nikodym_LowerBound_jetDim_eq_hilbert

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K) {r : ℕ} (hr : 1 ≤ r) :
    jetDim (I.map ι) (fun i ↦ algebraMap K K' (x i)) r = jetDim I x r := by
  rw [jetDim_eq_hilbert _ _ hr, jetDim_eq_hilbert _ _ hr, ← map_jetIdeal, hilbert_map]
end Nikodym.LowerBound
