-- Prove2me | solution 2 for P2M_Nikodym_LowerBound_AlgebraInterface_eq_lineIdeal_of_quotDim_eq_one__8c686075aee9
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:33:51.435814+00:00
-- url     : https://prove2.me/submissions/6be7e3f3-187b-4c7b-a79f-85ae8634b20f

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Theorems.hex_f0.hex_21.Thm_Nikodym_LowerBound_eq_lineIdeal_of_le_of_quotDim_le_one
import Theorems.hex_06.hex_ff.Thm_Nikodym_LowerBound_LineIn_le


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.AlgebraInterface
variable (K)
namespace Nikodym.LowerBound.AlgebraInterface
theorem _root_.solution :
    ∀ (I : Ideal (MvPolynomial (Fin d) K)), I.IsPrime → quotDim I = 1 → ∀ b v : Fin d → K,
      v ≠ 0 → I ≤ lineIdeal b v → I = lineIdeal b v := by
  intro I hI hdim b v hv hle
  haveI := hI
  exact eq_lineIdeal_of_le_of_quotDim_le_one hdim.le hv hle
end Nikodym.LowerBound.AlgebraInterface
