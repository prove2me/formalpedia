-- Prove2me | solution 1 for GlobalTheory.CharDegree.esymm_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:26:52.039342+00:00
-- url     : https://prove2.me/submissions/2c2b1b8f-71d2-425e-a489-8d289d29c61f

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_6e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharClassGradedDegree
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_d8.hex_36.Thm_GlobalTheory_ProjVar_Var_HasVal_sum
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CharDegree
open MvPolynomial
namespace GlobalTheory.CharDegree
theorem _root_.solution (r j : ℕ) : (esymm (Fin r) ℚ j).IsHomogeneous j := by
  rw [esymm]
  refine IsHomogeneous.sum _ _ _ fun t ht => ?_
  have := IsHomogeneous.prod t (fun i => (X i : MvPolynomial (Fin r) ℚ)) (fun _ => 1) fun i _ => isHomogeneous_X _ _
  rwa [Finset.sum_const, smul_eq_mul, Nat.mul_one, (Finset.mem_powersetCard.1 ht).2] at this
end GlobalTheory.CharDegree
