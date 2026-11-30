-- Prove2me | solution 1 for Spinor.isotropicSubmodule_ofIsCompl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:29:24.69658+00:00
-- url     : https://prove2.me/submissions/dfface66-a1f3-4763-89d1-19e0b1505f1a

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_14.hex_dc.Thm_Spinor_hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
attribute [local simp] Spinor.hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl



set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution
    {W U : Submodule K V} (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W)
    (hsplit : Module.finrank K V = 2 * Module.finrank K W) (hWU : IsCompl W U) :
    (HyperbolicPresentation.ofIsCompl (K := K) (Q := Q) (W := W) (U := U)
      hQ hW hsplit hWU).isotropicSubmodule = W := by
  exact hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
    (K := K) (Q := Q) (W := W) (U := U) hQ hW hsplit hWU
end Spinor
