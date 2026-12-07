-- Prove2me | solution 1 for GlobalTheory.CxForm.IsType.eq_smul_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:29:11.651532+00:00
-- url     : https://prove2.me/submissions/830a2154-6212-4a45-85e6-b161d4165846

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_fc.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprRealCurveForm
import Theorems.hex_e3.hex_ae.Thm_GlobalTheory_CxForm_IsType_repr_eq_zero_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat om0)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (IsRegVar BottChern ArRing ArChow HolAtlas Alt IsType IsReal dens chPart tdPart hermMat eval₂ bas relCot dRel IsRelAcyclic IsGenSmooth)
open GlobalTheory GlobalTheory.TorsionForm
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CxForm
namespace GlobalTheory.CxForm
namespace IsType
theorem _root_.solution {α : Alt 1} (h : IsType 1 1 α) :
    α = (bas 1).repr α Finset.univ • bas 1 Finset.univ := by
  refine (bas 1).ext_elem fun S => ?_
  rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
  by_cases hS : S = Finset.univ
  · rw [hS, Finsupp.single_eq_same, _root_.mul_one]
  · rw [h.repr_eq_zero_one hS, Finsupp.single_eq_of_ne hS, mul_zero]
end IsType
end GlobalTheory.CxForm
