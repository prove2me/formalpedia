-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsThetaRankinDensity_cpow_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T07:28:14.456309+00:00
-- url     : https://prove2.me/submissions/5523a5c6-a8e8-4c53-81d4-6fc3a52e0fd8

import Definitions.hex_02.hex_3d.Def_QEC_Coding_ExpanderCodes_LPSCuspPeterssonTrace
import Definitions.hex_86.hex_dd.Def_QEC_Coding_ExpanderCodes_LPSThetaCuspidalRemainder
import Definitions.hex_22.hex_df.Def_QEC_Coding_ExpanderCodes_LPSThetaRankinDensity
import Theorems.hex_72.hex_cb.Thm_QEC_Coding_TannerLiftedProduct_lpsCuspPeterssonDensity_cpow_integrable


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex MeasureTheory Set UpperHalfPlane Filter Asymptotics Topology
open scoped MatrixGroups UpperHalfPlane ModularForm Modular NNReal ComplexConjugate
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (q : ℕ) [Fact q.Prime] (hq4 : q%4=1) (s : ℂ) :
    IntegrableOn (fun τ : ℍ => (lpsThetaRankinDensity q hq4 τ:ℂ)*(τ.im:ℂ)^s) ModularGroup.fd := by
  let : NeZero ((4*q)^2) := ⟨by have := (Fact.out : q.Prime).pos;positivity⟩
  exact lpsCuspPeterssonDensity_cpow_integrable ((4*q)^2) (lpsThetaCuspidalRemainder q hq4) _
end QEC.Coding.TannerLiftedProduct
