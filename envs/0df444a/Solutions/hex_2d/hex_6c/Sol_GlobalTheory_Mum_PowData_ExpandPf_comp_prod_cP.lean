-- Prove2me | solution 1 for GlobalTheory.Mum.PowData.ExpandPf.comp_prod_cP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:41:20.481497+00:00
-- url     : https://prove2.me/submissions/9c447562-e58b-4ec4-a693-1b504191c49e

import Mathlib
import Definitions.hex_ab.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveValueOfRingElementPsiRelation
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteNormalising
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBiextensionExpansionGeneratorOfTauBimult
import Theorems.hex_eb.hex_5d.Thm_GlobalTheory_Mum_PowData_ExpandPf_cPoint_sum
import Theorems.hex_f7.hex_ef.Thm_GlobalTheory_EighthPower_comp_prod_zpow
import Theorems.hex_b7.hex_dc.Thm_GlobalTheory_Mum_PowData_comp_prod_zpow
import Theorems.hex_15.hex_ad.Thm_GlobalTheory_PosDefAmple_comp_prod_zpow
import Theorems.hex_b1.hex_d1.Thm_GlobalTheory_PowerAdjoint_comp_prod_zpow
import Theorems.hex_7c.hex_c4.Thm_GlobalTheory_PowerTangent_comp_prod_zpow
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two GlobalTheory.PolDeg GlobalTheory.CechPic
open GlobalTheory.Mum.PowData
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.PowData GlobalTheory.Mum.PowData.ExpandPf
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {K : Type} [Fintype K] {T : Over (Sp R)}
  (x : T ⟶ D.P.A) (y : K → (T ⟶ D.P.A))
namespace GlobalTheory.Mum.PowData.ExpandPf
theorem _root_.solution {p : TK R ⟶ T} {b : K → D.X} (hy : ∀ i, p ≫ y i = toUnit _ ≫ D.c (b i)) (w : K → ℤ) :
    p ≫ ∏ i, y i ^ w i = DVR.cP D (TK R) (∑ i, w i • b i) := by
  rw [comp_prod_zpow, cPoint_sum]
  exact Finset.prod_congr rfl fun i _ => by rw [hy i]; rfl
end GlobalTheory.Mum.PowData.ExpandPf
