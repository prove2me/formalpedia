-- Prove2me | solution 1 for GlobalTheory.GermSectionCompare.psTrunc_X_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:50:21.798659+00:00
-- url     : https://prove2.me/submissions/f831ef44-4872-42c8-9333-5ac200dd98e4

import Mathlib
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_PrimitiveGermFrames
import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
import Definitions.hex_79.hex_e1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDJet
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
import Definitions.hex_9d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsGermGIffExistsFrame
import Theorems.hex_17.hex_40.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_mem_orig_pow_of
import Theorems.hex_56.hex_2a.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_coeff_psTrunc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GermSectionCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws GlobalTheory.IndefiniteRowSideFullHecke.PrimitiveGermFrames Formalism.MainNotions.ModuliIntegralCharts.H1.GermD
variable {S : Type} [CommRing S] {d : ℕ}
namespace GlobalTheory.GermSectionCompare
theorem _root_.solution {κ : Type} [Fintype κ] [DecidableEq κ] (m : ℕ) (i : κ) :
    psTrunc m (MvPowerSeries.X i : MvPowerSeries κ S) - MvPolynomial.X i ∈ orig S κ ^ (m + 1) := by
  refine mem_orig_pow_of fun e he => ?_
  by_contra hlt
  apply MvPolynomial.mem_support_iff.1 he
  rw [MvPolynomial.coeff_sub, Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun.coeff_psTrunc _ _ _ (by omega), ← MvPolynomial.coe_X,
    MvPolynomial.coeff_coe, sub_self]
end GlobalTheory.GermSectionCompare
