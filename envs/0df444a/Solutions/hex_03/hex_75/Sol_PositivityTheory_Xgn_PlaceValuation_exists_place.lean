-- Prove2me | solution 1 for PositivityTheory.Xgn.PlaceValuation.exists_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:54:22.305131+00:00
-- url     : https://prove2.me/submissions/befd8a87-599b-4b77-9c82-745254fc5a3e

import Mathlib
import Mathlib
import Definitions.hex_b8.hex_e2.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasBareNormDisc
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_1b.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormLeOneIffLogValuation
import Definitions.hex_8c.hex_b5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_KappaIntegralBound
import Definitions.hex_db.hex_6e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_LineFunctionPlaceValuation
import Theorems.hex_06.hex_c3.Thm_Bl_DetNormLeProdRows_goal1
import Theorems.hex_c2.hex_22.Thm_Bl_DiscreteValuationQuotients_goal1
import Theorems.hex_88.hex_03.Thm_Bl_FirstBlockLemmaE_goal1
import Theorems.hex_43.hex_c4.Thm_Bl_FirstBlockLemmaK_goal1
import Theorems.hex_04.hex_1d.Thm_Bl_FirstBlockLemmaL_goal1
import Theorems.hex_44.hex_98.Thm_Bl_KappaIntegralBound_goal1
import Theorems.hex_4d.hex_8b.Thm_Bl_SecondBlockLemmaL_goal1
import Theorems.hex_c9.hex_4d.Thm_Bl_SecondBlockLemmaM_goal1
import Theorems.hex_1f.hex_89.Thm_Bl_general_b_fact_alt_form_goal1
import Theorems.hex_9c.hex_0e.Thm_Bl_general_b_fact_bis_form_goal1
import Theorems.hex_01.hex_56.Thm_Bl_general_b_fact_left_extra_goal1
import Theorems.hex_f6.hex_0f.Thm_Bl_general_b_fact_left_form_goal1
import Theorems.hex_f1.hex_ff.Thm_Bl_general_b_fact_left_more_goal1
import Theorems.hex_34.hex_a9.Thm_Bl_general_b_fact_rest_goal1
import Theorems.hex_56.hex_23.Thm_Bl_general_b_fact_right_ter_form_goal1
import Theorems.hex_8d.hex_c5.Thm_Bl_general_b_fact_side_goal1
import Theorems.hex_27.hex_1d.Thm_P2M_Bl_general_b_fact_second_______goal1_d3261d09d138
import Theorems.hex_11.hex_d2.Thm_P2M_Bl_general_b_fact_second____goal1_4dd01fbd6af8
import Theorems.hex_fc.hex_e0.Thm_P2M_Bl_general_b_fact_second___goal1_ca370a2b430e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Br
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.PlaceValuation
namespace PositivityTheory.Xgn.PlaceValuation
theorem _root_.solution {K : Type} [Field K] [NumberField K] (p : Nat.Primes) (κ : K →+* ℂ_[p]) :
    ∃ la : HeightOneSpectrum (𝓞 K), ∀ a : K, la.valuation K a ≤ 1 ↔ ‖κ a‖ ≤ 1 :=
  _root_.Bl.KappaIntegralBound.goal1 p κ
end PositivityTheory.Xgn.PlaceValuation
