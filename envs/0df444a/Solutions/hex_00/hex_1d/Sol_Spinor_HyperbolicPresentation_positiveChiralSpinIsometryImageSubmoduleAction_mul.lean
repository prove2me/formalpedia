-- Prove2me | solution 1 for Spinor.HyperbolicPresentation.positiveChiralSpinIsometryImageSubmoduleAction_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:36:03.892168+00:00
-- url     : https://prove2.me/submissions/c7412200-355d-4495-925b-c16b86dd7d1a

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map


set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
variable [FiniteDimensional K V]
namespace Spinor.HyperbolicPresentation
theorem _root_.solution
    (P : HyperbolicPresentation Q)
    (g h : MonoidHom.range (spinIsometryRepresentation (Q := Q)))
    (L : Submodule K P.positiveChiralSpinorModule) :
    P.positiveChiralSpinIsometryImageSubmoduleAction (g * h) L =
      P.positiveChiralSpinIsometryImageSubmoduleAction g
        (P.positiveChiralSpinIsometryImageSubmoduleAction h L) := by
  let xg : spinGroup Q := Classical.choose g.property
  let xh : spinGroup Q := Classical.choose h.property
  have hxg : spinIsometryRepresentation (Q := Q) xg = g :=
    Classical.choose_spec g.property
  have hxh : spinIsometryRepresentation (Q := Q) xh = h :=
    Classical.choose_spec h.property
  have hxgh : spinIsometryRepresentation (Q := Q) (xg * xh) = g * h := by
    ext v
    change (spinIsometryRepresentation (Q := Q) (xg * xh)) v = ((g * h : _) : Q.IsometryEquiv Q) v
    rw [map_mul, hxg, hxh]
    rfl
  rw [P.positiveChiralSpinIsometryImageSubmoduleAction_eq_map (g * h) (xg * xh) hxgh L]
  rw [P.positiveChiralSpinIsometryImageSubmoduleAction_eq_map h xh hxh L]
  rw [P.positiveChiralSpinIsometryImageSubmoduleAction_eq_map g xg hxg
    (L.map (P.positiveChiralSpinRepresentation xh))]
  rw [map_mul]
  exact submodule_map_mul_end_eq L (P.positiveChiralSpinRepresentation xg)
    (P.positiveChiralSpinRepresentation xh)
end Spinor.HyperbolicPresentation
