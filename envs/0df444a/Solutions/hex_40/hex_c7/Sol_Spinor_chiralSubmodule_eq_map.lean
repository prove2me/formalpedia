-- Prove2me | solution 1 for Spinor.chiralSubmodule_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:19:36.141132+00:00
-- url     : https://prove2.me/submissions/08ce277b-b81d-475b-9fc3-60a422f262d4

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map


set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
namespace Spinor
theorem _root_.solution (i : ZMod 2) :
    chiralSubmodule (R := R) (M := M) Q i =
      (CliffordAlgebra.evenOdd Q i).map (CliffordAlgebra.equivExterior Q).toLinearMap := by
  ext x
  rw [chiralSubmodule, Submodule.map_equiv_eq_comap_symm]
end Spinor
