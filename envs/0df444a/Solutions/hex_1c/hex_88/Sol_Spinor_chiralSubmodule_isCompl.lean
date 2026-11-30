-- Prove2me | solution 1 for Spinor.chiralSubmodule_isCompl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:20:13.853159+00:00
-- url     : https://prove2.me/submissions/bafff253-ce4a-497b-ba91-7b9206a7c7e2

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Theorems.hex_40.hex_c7.Thm_Spinor_chiralSubmodule_eq_map
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.evenSplitSpin_smul_def
attribute [local simp] Spinor.oddSplitSpin_smul_def
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff



set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
namespace Spinor
theorem _root_.solution :
    IsCompl (positiveChiral (R := R) (M := M) Q) (negativeChiral (R := R) (M := M) Q) := by
  have h :
      IsCompl
        ((Submodule.orderIsoMapComap (CliffordAlgebra.equivExterior Q)) (CliffordAlgebra.evenOdd Q 0))
        ((Submodule.orderIsoMapComap (CliffordAlgebra.equivExterior Q)) (CliffordAlgebra.evenOdd Q 1)) :=
    (OrderIso.isCompl_iff (Submodule.orderIsoMapComap (CliffordAlgebra.equivExterior Q))
      (x := CliffordAlgebra.evenOdd Q 0) (y := CliffordAlgebra.evenOdd Q 1)).1
      (CliffordAlgebra.evenOdd_isCompl (Q := Q))
  simpa [positiveChiral, negativeChiral, chiralSubmodule_eq_map] using h
end Spinor
