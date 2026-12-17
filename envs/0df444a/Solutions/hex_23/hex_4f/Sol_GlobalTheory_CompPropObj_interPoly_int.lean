-- Prove2me | solution 1 for GlobalTheory.CompPropObj.interPoly_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:20:29.175021+00:00
-- url     : https://prove2.me/submissions/ada24a34-8e55-4c9f-9f2a-d83761c64ad2

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_18.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordUShimOf
import Definitions.hex_21.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongerPublishedHypothesesImplyStatement
import Definitions.hex_f3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereIntersectionPolynomialStatement
import Definitions.hex_5d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedBoundaryDivisorSumStatement
import Definitions.hex_92.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialPowerEqOfIntegralPointsStatement
import Definitions.hex_e2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsSumToVolumeProportional
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_6b.hex_ee.Thm_Formalism_FourierDecayAlt_P_MajorantIntegrals_volC
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_bc.hex_03.Thm_GlobalTheory_ProjVar_Var_interPoly_prod_sum
import Theorems.hex_2b.hex_e1.Thm_GlobalTheory_ShFam_Mumford_src
import Theorems.hex_33.hex_c4.Thm_GlobalTheory_T_weighted_boundary_divisor_sum
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.CompPropObj
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs
namespace GlobalTheory.CompPropObj
theorem _root_.solution (hM : GlobalTheory.Published.MumfordProportionality) {D : D7} (O : Setup D) (c : O.s.Comp)
    (la : D.what₂.Tau → Fin O.N → ℤ) :
    (O.var c).interPoly (fun x : DV.Rt D.what₂.Tau O.N => GlobalTheory.ShFam.Pad.divOf (O.Φ.C c) (O.ex x))
      ((∑ x, C ((-la x.1 x.2 : ℤ) : ℝ) * X x) ^ (O.var c).dim) =
    (O.s.cx O.L O.B O.fl).volC c * Formalism.DegreeFormula.flagDeg D.what₂.Tau O.N (fun τ i => (la τ i : ℝ)) := by
  rw [← Fin.prod_const, GlobalTheory.ProjVar.Var.interPoly_prod_sum, GlobalTheory.T.weighted_boundary_divisor_sum]
  exact GlobalTheory.ShFam.Mumford.src hM O.s O.L O.Φ c la
end GlobalTheory.CompPropObj
