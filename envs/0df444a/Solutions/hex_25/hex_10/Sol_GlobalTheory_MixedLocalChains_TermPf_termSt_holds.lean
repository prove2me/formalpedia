-- Prove2me | solution 1 for GlobalTheory.MixedLocalChains.TermPf.termSt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T07:36:07.722699+00:00
-- url     : https://prove2.me/submissions/da1070d0-491b-4868-96c2-60a2da300733

import Mathlib
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e3.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteTwistingNotIsGenerator
import Definitions.hex_d0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmEx
import Definitions.hex_2a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticMixedVolumeParameterMaxTwo
import Definitions.hex_f6.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationEmbeddingHeightsPlaceStatement
import Definitions.hex_e8.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceValuationIntegralCriterionStatement
import Definitions.hex_54.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TermStatementOfAlteration
import Theorems.hex_0d.hex_e0.Thm_Formalism_L2_Geo_wtL_sum
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_d3.hex_46.Thm_GlobalTheory_ShFam_Pad_AdmTest_exists_placeW_nonunit
import Theorems.hex_fb.hex_f3.Thm_GlobalTheory_ShFam_Pad_AdmTest_placeW_spec
import Theorems.hex_18.hex_17.Thm_GlobalTheory_ShFam_Pad_admEx
import Theorems.hex_cb.hex_20.Thm_GlobalTheory_ShFam_Pad_placeW_spec
import Theorems.hex_14.hex_c5.Thm_GlobalTheory_ShFam_ParamTwo_arMix_eq_max_two
import Theorems.hex_da.hex_b1.Thm_GlobalTheory_T_place_valuation_integral_criterion
import Theorems.hex_34.hex_6a.Thm_GlobalTheory_T_valuation_embedding_heights_place
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MixedLocalChains GlobalTheory.MixedLocalChains.TermPf
namespace GlobalTheory.MixedLocalChains.TermPf
theorem _root_.solution : GlobalTheory.Published.RegularAlteration → GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → TermSt := by
  intro hA h2 hH D O hO p _ hp2 hU hlev
  classical
  choose jc hjc hnu using fun la : Formalism.L2.Geo.PlL D p => AdmTest.exists_placeW_nonunit D p la
  choose z _ using fun la => admEx O.S O.κ p Fact.out (placeW D p la (jc la)) (hnu la) 3 (one_add_lt_three Fact.out)
  letI := Formalism.L2.Geo.finPl D p
  refine ⟨Formalism.L2.Geo.PlL D p, Formalism.L2.Geo.finPl D p, Formalism.L2.Geo.wtL D p, fun la => placeW D p la (jc la), hnu, jc, z,
    fun la => (AdmTest.placeW_spec (hjc la)).2, ⟨Formalism.L2.Geo.wtL_sum D p, ?_, ?_⟩⟩
  · intro Sx R τ0 τ' hτ i i' hi G hG
    rw [ParamTwo.arMix_eq_max_two D O hO Sx R p]
    exact GlobalTheory.T.valuation_embedding_heights_place hA h2 hH D O hO p hp2 hU hlev _ hnu jc (fun la => (AdmTest.placeW_spec (hjc la)).2)
      (fun la => (AdmTest.placeW_spec (hjc la)).1) z Sx (max R 2) (le_max_right _ _) τ0 τ' hτ i i' hi G hG
  · intro Sx R τ0 τ' hτ i i' hi G hG
    rw [ParamTwo.arMix_eq_max_two D O hO Sx R p]
    exact GlobalTheory.T.place_valuation_integral_criterion hA h2 hH D O hO p hp2 hU hlev _ hnu jc (fun la => (AdmTest.placeW_spec (hjc la)).2)
      (fun la => (AdmTest.placeW_spec (hjc la)).1) z Sx (max R 2) (le_max_right _ _) τ0 τ' hτ i i' hi G hG
end GlobalTheory.MixedLocalChains.TermPf
