-- Prove2me | solution 1 for Spinor.positiveChiral_zero_eq_evenExteriorSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:26:44.749805+00:00
-- url     : https://prove2.me/submissions/e6cfd51a-2cb1-44c3-9246-d2c860f1be35

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Theorems.hex_5d.hex_dc.Thm_Spinor_zero_evenOdd_zero_eq_evenExteriorSubmodule

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
variable {K : Type uR} [Field K]
variable {V : Type uM} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (W : Submodule K V)
variable [Invertible (2 : K)]
omit [FiniteDimensional K V]
namespace Spinor
theorem _root_.solution :
    positiveChiral (R := K) (M := W) (0 : QuadraticForm K W) =
      evenExteriorSubmodule (K := K) W := by
  ext x
  rw [mem_positiveChiral_iff, equivExterior_zero_symm_apply (K := K) (W := W) x]
  rw [zero_evenOdd_zero_eq_evenExteriorSubmodule (K := K) (W := W)]
end Spinor
