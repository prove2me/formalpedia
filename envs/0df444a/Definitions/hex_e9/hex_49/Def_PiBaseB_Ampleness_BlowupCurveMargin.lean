-- Prove2me | Definitions.hex_e9.hex_49.Def_PiBaseB_Ampleness_BlowupCurveMargin
-- name    : PiBaseB_Ampleness_BlowupCurveMargin
-- status  : Definition
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:16:59.026052+00:00
-- url     : https://prove2.me/theorems/e949c172-96c1-5e5c-b831-0cff4ef5a72f
-- title:
--   Pole degrees and total contact with the interpolation centers
-- statement:
--   For a curve described by rational functions, these definitions measure the contribution from poles and the total contact with the chosen centers. They are the two terms compared in the curve estimate.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Ampleness/BlowupCurveMargin.lean

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_1d.hex_75.Def_PiBaseB_Geometry_AdmissibleCurveWeights

/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.BlowupCurveMargin
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
open NumericalAmpleness
variable {B X : Scheme.{0}}

variable (d : OAI.PiExponent.InterpolationDatum)
variable {E : Type*} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]

def _root_.OAI.PiExponent.BlowupCurveMargin.General.contactSum (y : E) (x : Fin d.m → E)
    (hgen : IntermediateField.adjoin ℂ
      (Set.range (Fin.cases y x : Fin (d.m+1) → E)) = ⊤)
    (htrdeg : Algebra.trdeg ℂ E = 1) : ℝ :=
  let hres := PlaceLocalRing.residue_integral htrdeg.le
  let hfinite := CurveParameterFinite.finite_over_every_parameter ℂ E htrdeg
  let z : Fin (d.m+1) → E := Fin.cases y x
  let hz := CurveInequality.nonconstant_coordinates z hgen htrdeg
  ∑ q ∈ CurveContactFamily.places hfinite z d.curveCenters hz,
    (CurveContactFamily.contact hres hfinite z d.curveCenters hz d.curveJetWeights q : ℝ)

def _root_.OAI.PiExponent.BlowupCurveMargin.General.poleDegree (y : E) (x : Fin d.m → E) (htrdeg : Algebra.trdeg ℂ E = 1) : ℝ :=
  CurveContactSum.weightedDegree
    (CurveParameterFinite.finite_over_every_parameter ℂ E htrdeg)
    (Fin.cases y x : Fin (d.m+1) → E) d.curveDegreeWeights

end PiExponent.BlowupCurveMargin

end

end OAI


