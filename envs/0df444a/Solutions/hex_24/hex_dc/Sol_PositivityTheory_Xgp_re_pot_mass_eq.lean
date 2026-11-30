-- Prove2me | solution 1 for PositivityTheory.Xgp.re_pot.mass_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:56:08.287162+00:00
-- url     : https://prove2.me/submissions/fb6e00bf-99c4-4c31-bb37-d03cb3b8f1a7

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_03.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralCongrPotentials
import Definitions.hex_f4.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralMultilinearExpansion
import Definitions.hex_53.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityProperties
import Definitions.hex_64.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FormPolyIsHomogeneousAndEval
import Definitions.hex_50.hex_4a.Def_Development_WeilBound_CoreStatements_FlagImmersions_CombLineSmoothConjInvariant
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ff.hex_cc.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XRePot
import Theorems.hex_e1.hex_32.Thm_PositivityTheory_Xgp_re_pot_isC2At_of_isPotential
import Theorems.hex_3d.hex_19.Thm_PositivityTheory_Xgp_re_pot_isNull_compl_univ
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_degree
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_67.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_PB_mInt_congr_samePot
import Theorems.hex_8d.hex_52.Thm_ReciprocityTheory_AnForm_M_degreeFormula
import Theorems.hex_05.hex_63.Thm_ReciprocityTheory_AnForm_M_isPotentialPullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.re_pot
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace PositivityTheory.Xgp.re_pot
theorem _root_.solution {D : ℕ} {σ : Type} {S : AnSys D σ} {P : Ideal (MRing ι)} (Re : Realis S P)
    (Q : Fin D → LocPot Re.R.X) (Φ : Fin D → LocPot S.X) (hΦ : ∀ j, IsPotential S.A (Φ j))
    (hS : ∀ j, SamePot Re.R.A Set.univ (Q j) ((Φ j).pullback Re.π Re.holo.1)) :
    mInt Re.R.A Q (fun _ => 1) = Re.deg * mInt S.A Φ (fun _ => 1) := by
  rw [← degreeFormula S.A Re.R.A Re.π Re.holo Re.deg Re.br Re.degree Φ hΦ _ continuous_const]
  exact (mInt_congr_samePot D Re.R.X Re.R.A Set.univ Q _ _ _ (isNull_compl_univ _) hS
    (fun j x _ => isC2At_of_isPotential _ (isPotentialPullback S.A Re.R.A Re.π Re.holo _ (hΦ j)) x)
    (fun _ _ => rfl)).1
end PositivityTheory.Xgp.re_pot
