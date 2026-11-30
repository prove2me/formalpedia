-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Kill.partial_derivative_first_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:17:19.175002+00:00
-- url     : https://prove2.me/submissions/f8800efd-f354-43e7-8b6c-d7167b71aa28

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermPointsNoConstantTermFirstZero
import Definitions.hex_1a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalModuleActionLawsStatement
import Definitions.hex_66.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiplicationByPFactorsFrobeniusStatement
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormulaStatement
import Definitions.hex_ac.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowerSeriesPowPFrobeniusStatement
import Definitions.hex_a3.hex_19.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaKernelDerivativeVanishes
import Theorems.hex_3c.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_Kill_pd_pt_eq
import Theorems.hex_a7.hex_fb.Thm_GlobalTheory_DerivEndo_cc_pt
import Theorems.hex_33.hex_4d.Thm_GlobalTheory_DerivEndo_noConst_two
import Theorems.hex_38.hex_7b.Thm_GlobalTheory_DerivEndo_pderiv_ev
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_69.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_pderiv_ev
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_ca.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_pt
import Theorems.hex_0e.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pderiv_ev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.HtPt.Cb.scl_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Kill
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.DerivEndo
variable {R : Type} [CommRing R] {d : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Kill
theorem _root_.solution (h : PS R 2 d) (b : Pt R 3 d) (hb0 : ∀ l, constantCoeff (b l) = 0)
    (hb : ∀ i l, pderiv R ((0 : Fin 3), i) (b l) = 0) (i : Fin d) :
    pderiv R ((0 : Fin 3), i) (ev (n := 3) ![pt R d 0, b] h) =
      ev (n := 3) ![pt R d 0, b] (pderiv R ((0 : Fin 2), i) h) := by
  rw [pderiv_ev (noConst_two (cc_pt 0) hb0), Fin.sum_univ_two]
  simp [pt, pd_pt_eq, hb]
end GlobalTheory.CompanionTheory.Ar.Kill
