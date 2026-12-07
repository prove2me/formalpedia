-- Prove2me | solution 1 for GlobalTheory.CxForm.repr_const_add_eq_curveForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:35:27.159909+00:00
-- url     : https://prove2.me/submissions/1c2c8e05-6fea-42d3-8398-2a896e952ee4

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_fc.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprRealCurveForm
import Theorems.hex_7d.hex_c3.Thm_GlobalTheory_CxForm_repr_univ_one
import Theorems.hex_e3.hex_ae.Thm_GlobalTheory_CxForm_IsType_repr_eq_zero_one
import Theorems.hex_3a.hex_c5.Thm_GlobalTheory_CxForm_dens_re_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_86.hex_6f.Thm_GlobalTheory_CxForm_bas_empty
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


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
theorem _root_.solution : ∀ (t : ℝ) (α : Alt 1), IsType 1 1 α → IsReal α → ⇑((bas 1).repr (algebraMap ℂ (Alt 1) t + α)) = curveForm t (dens α).re := by
  intro t α h hr
  funext S
  have hne : (∅ : Finset (Fin (1 + 1))) ≠ Finset.univ := by decide
  rw [map_add, Finsupp.add_apply, Algebra.algebraMap_eq_smul_one, ← bas_empty, map_smul, Module.Basis.repr_self,
    Finsupp.smul_apply, smul_eq_mul, curveForm]
  split_ifs with h₁ h₂
  · rw [h₁, Finsupp.single_eq_same, h.repr_eq_zero_one hne, _root_.mul_one, add_zero]
  · rw [h₂, Finsupp.single_eq_of_ne hne.symm, mul_zero, zero_add, repr_univ_one, dens_re_one h hr]
  · rw [Finsupp.single_eq_of_ne h₁, h.repr_eq_zero_one h₂, mul_zero, add_zero]
end GlobalTheory.CxForm
