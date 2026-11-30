-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Kill.dz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:24:45.462132+00:00
-- url     : https://prove2.me/submissions/2eaa29f1-7185-4c3f-85d1-6808f7b08f20

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermPointsNoConstantTermFirstZero
import Definitions.hex_1a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalModuleActionLawsStatement
import Definitions.hex_66.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiplicationByPFactorsFrobeniusStatement
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormulaStatement
import Definitions.hex_ac.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowerSeriesPowPFrobeniusStatement
import Definitions.hex_a3.hex_19.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaKernelDerivativeVanishes
import Theorems.hex_3e.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_Kill_cc_ptPow
import Theorems.hex_48.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_Kill_pd_ptPow_char
import Theorems.hex_db.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_Kill_cc_pd
import Theorems.hex_e2.hex_06.Thm_GlobalTheory_DerivEndo_add_pt
import Theorems.hex_ee.hex_c9.Thm_GlobalTheory_DerivEndo_dy_y
import Theorems.hex_56.hex_23.Thm_GlobalTheory_DerivEndo_ev_add
import Theorems.hex_ac.hex_4d.Thm_GlobalTheory_DerivEndo_ev_mul
import Theorems.hex_e6.hex_ba.Thm_GlobalTheory_DerivEndo_ev_sum
import Theorems.hex_c1.hex_75.Thm_GlobalTheory_DerivEndo_ev_zero
import Theorems.hex_1a.hex_8f.Thm_GlobalTheory_DerivEndo_germPointsNoConstantTerm_first_zero
import Theorems.hex_d5.hex_92.Thm_GlobalTheory_DerivEndo_germ_ev_restrict_axis_groupLaw
import Theorems.hex_55.hex_d9.Thm_GlobalTheory_DerivEndo_germ_ev_restrict_axis_second_point
import Theorems.hex_69.hex_ac.Thm_GlobalTheory_DerivEndo_noConst_one
import Theorems.hex_33.hex_4d.Thm_GlobalTheory_DerivEndo_noConst_two
import Theorems.hex_38.hex_7b.Thm_GlobalTheory_DerivEndo_pderiv_ev
import Theorems.hex_07.hex_28.Thm_GlobalTheory_DerivEndo_pderiv_second_of_ev_first_point
import Theorems.hex_d0.hex_b6.Thm_PositivityTheory_HtPt_Ca_ev_zero
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_96.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Germ_ev_mul
import Theorems.hex_17.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_add
import Theorems.hex_3a.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_mul
import Theorems.hex_3a.hex_0d.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_sum
import Theorems.hex_69.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_pderiv_ev
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_69.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_add
import Theorems.hex_03.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_mul
import Theorems.hex_e3.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_sum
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
theorem _root_.solution {p : ℕ} [CharP R p] (G : FGLaw R d) (f : PS R 1 d) (c : PS R 2 d) (hp : p ≠ 0)
    (hadd : ev (n := 2) ![pt R d 0] f + ev (n := 2) ![pt R d 1] f =
      ev (n := 2) ![ptPow R d p 0, ptPow R d p 1] c + ev (n := 2) ![addOf G.F (pt R d 0) (pt R d 1)] f)
    (j : Fin d) :
    ∑ k, pderiv R ((0 : Fin 1), k) f * ev (n := 1) ![pt R d 0, 0] (pderiv R ((1 : Fin 2), j) (G.F k)) =
      C (coeff (Finsupp.single ((0 : Fin 1), j) 1) f) := by
  have nc : NoConst (![ptPow R d p 0, ptPow R d p 1] : Fin 2 → Pt R 2 d) :=
    noConst_two (cc_ptPow hp 0) (cc_ptPow hp 1)
  have hc : pderiv R ((1 : Fin 2), j) (ev (n := 2) ![ptPow R d p 0, ptPow R d p 1] c) = 0 := by
    rw [pderiv_ev nc]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun i _ => ?_
    have : pderiv R ((1 : Fin 2), j) ((![ptPow R d p 0, ptPow R d p 1] : Fin 2 → Pt R 2 d) a i) = 0 := by
      fin_cases a
      · exact pd_ptPow_char _ _ _
      · exact pd_ptPow_char _ _ _
    rw [this, mul_zero]
  have hF : addOf G.F (pt R (n := 2) d 0) (pt R d 1) = G.F := add_pt G
  have h := congrArg (fun g => ev (n := 1) ![pt R d 0, 0] (pderiv R ((1 : Fin 2), j) g)) hadd
  rw [hF] at h
  simp only [map_add, GlobalTheory.DerivEndo.ev_add germPointsNoConstantTerm_first_zero, pderiv_second_of_ev_first_point, dy_y, hc, germ_ev_restrict_axis_second_point, GlobalTheory.DerivEndo.ev_zero germPointsNoConstantTerm_first_zero,
    zero_add, pderiv_ev (noConst_one G.const), Fin.sum_univ_one, Matrix.cons_val_zero,
    GlobalTheory.DerivEndo.ev_sum germPointsNoConstantTerm_first_zero, GlobalTheory.DerivEndo.ev_mul germPointsNoConstantTerm_first_zero, germ_ev_restrict_axis_groupLaw, cc_pd] at h
  exact h.symm
end GlobalTheory.CompanionTheory.Ar.Kill
