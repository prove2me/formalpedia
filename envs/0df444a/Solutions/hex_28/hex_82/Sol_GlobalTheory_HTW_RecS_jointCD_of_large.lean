-- Prove2me | solution 1 for GlobalTheory.HTW.RecS.jointCD_of_large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:15:10.313061+00:00
-- url     : https://prove2.me/submissions/d4d9a998-d632-4d0f-b243-c104ecd49fa0

import Mathlib
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThickLetterWordLatticeSurjectionHypotheses
import Definitions.hex_46.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HodgeTateJumpsAtModulesForSign
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_13.hex_33.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WordConditionsCommonNaturalRepresentationStatement
import Definitions.hex_39.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThickLetterWordHypothesesOfCommonConditionsStatement
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlternatingWordHypothesesEveryLatticeSurjectionStatement
import Definitions.hex_de.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElevenLeInertOddPrimeImagQuadraticLargeScaleStatement
import Definitions.hex_2f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobGIsArithFrobAndSignStatement
import Definitions.hex_49.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceCompletionLeMaxUnramifiedAway2qdStatement
import Definitions.hex_6c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualSizeWordBoxesAndSizesStatement
import Definitions.hex_88.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualSizeWordInertDichotomyStatement
import Definitions.hex_8f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParametersPageLargeScaleBoundsOfLargeScaleStatement
import Definitions.hex_55.hex_11.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPrimeWordConditionsOfLargeScale
import Theorems.hex_53.hex_2e.Thm_GlobalTheory_HTW_Rec_InertUnr_ne_two
import Theorems.hex_bd.hex_f6.Thm_GlobalTheory_T_alternatingWord_hypotheses_every_lattice_surjection
import Theorems.hex_d0.hex_58.Thm_GlobalTheory_T_eleven_le_inertOddPrimeImagQuadratic_large_scale
import Theorems.hex_d9.hex_f8.Thm_GlobalTheory_T_frobG_isArithFrobAt_and_sign_eq_jacobiSym
import Theorems.hex_03.hex_64.Thm_GlobalTheory_T_placeCompletion_le_maxUnramified_away_2qd
import Theorems.hex_11.hex_1c.Thm_GlobalTheory_T_roomy_of_large_scale
import Theorems.hex_cc.hex_9a.Thm_GlobalTheory_T_thickLetterWord_hypotheses_of_common_conditions
import Theorems.hex_a4.hex_04.Thm_GlobalTheory_T_twistedDualSizeWord_boxesAndSizes
import Theorems.hex_e6.hex_31.Thm_GlobalTheory_T_twistedDualSizeWord_inert_dichotomy
import Theorems.hex_c7.hex_dd.Thm_GlobalTheory_T_wordConditions_common_natural_representation
import Theorems.hex_20.hex_3e.Thm_UpperTheory_Small_ne_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.RecS
namespace GlobalTheory.HTW.RecS
theorem _root_.solution : ∀ eps ez A : ℝ, 0 < eps → 0 < ez → ∃ x0 : ℝ, ∀ (D : D7) (L : SizeData₂ D) (Pm : ParameterChoice' D L)
    (HW : HWOf D.loc), L.sc.eps = eps → L.sc.ez = ez → Pm.CLw ≤ A → x0 ≤ L.sc.x → LocalSituation.adm7 D →
    (∀ i, TruncatedSeriesCountingIdentities.FontaineAtPlacesOverL (D := D) i) → LJ.ConclusionJa D → RecS.JointCD L HW := by
  intro eps ez A heps hez
  obtain ⟨x1, h1⟩ := GlobalTheory.T.roomy_of_large_scale eps 100 A heps le_rfl
  obtain ⟨x2, h2⟩ := GlobalTheory.T.eleven_le_inertOddPrimeImagQuadratic_large_scale ez hez
  refine ⟨max x1 x2, ?_⟩
  intro D L Pm HW he hZ hA hx hadm hfont hja i hin r ρ π hpt w hw
  have hR : Roomy L 100 := h1 D L Pm he hA (le_trans (le_max_left _ _) hx)
  have h11 : 11 ≤ D.nd.l i := h2 D L _ hZ (le_trans (le_max_right _ _) hx) Fact.out hin
  have hn2 := hin.ne_two
  have hj := hin.2.2.2
  refine ⟨GlobalTheory.T.placeCompletion_le_maxUnramified_away_2qd D.nbr i w hw hin.1 hin.2.1 hin.2.2.1, ?_⟩
  intro Cx hG
  obtain ⟨ε, g, hg, hB⟩ := GlobalTheory.T.wordConditions_common_natural_representation L 100 HW i r ρ π w hw Cx hG hR hadm hfont hja hpt hin.1 hin.2.1 hin.2.2.1
  have hs := (GlobalTheory.T.frobG_isArithFrobAt_and_sign_eq_jacobiSym D (D.nd.l i) hin.1 hin.2.1 hin.2.2.1).2
  have hm : (DV.frobG D (D.nd.l i)).1.2 = -1 := by
    refine (Int.units_eq_one_or _).resolve_left fun h => hj ?_
    rw [← hs, h]; rfl
  have hm' : ((DV.frobG D (D.nd.l i))⁻¹).1.2 = -1 := by
    change ((DV.frobG D (D.nd.l i)).1.2)⁻¹ = -1
    rw [hm]; rfl
  refine ⟨_, hB, GlobalTheory.T.thickLetterWord_hypotheses_of_common_conditions L HW i r ρ π w hw Cx hG _ hn2 hB, h11,
    GlobalTheory.T.twistedDualSizeWord_boxesAndSizes L 100 _ ε g _ hR hg, ?_⟩
  rcases GlobalTheory.T.twistedDualSizeWord_inert_dichotomy L 100 _ ε g _ _ hR hg h11 hm' with h | ⟨d, hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨d, hd, GlobalTheory.T.alternatingWord_hypotheses_every_lattice_surjection L HW i r ρ π w hw Cx hG _ d h11 hB hd⟩
end GlobalTheory.HTW.RecS
