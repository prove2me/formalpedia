-- Prove2me | solution 1 for Formalism.MainNotions.SchurRelationsDiscreteSeries.pMain_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:16:18.256127+00:00
-- url     : https://prove2.me/submissions/1816f692-a912-4024-8565-a22c48a63c53

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_2a.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker
import Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_e8.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SchurRelationsDiscreteSeries
import Theorems.hex_5d.hex_88.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_lemma_M_prime_hypothesis
import Theorems.hex_33.hex_95.Thm_Formalism_MainNotions_AdmissibleBoundsFromSource_lemma_M_prime_hypothesis
import Theorems.hex_4b.hex_44.Thm_Formalism_MainNotions_NonGenericAndKTwoTheorems_lemma_M_prime_hypothesis
import Theorems.hex_11.hex_ab.Thm_Formalism_MainNotions_RadialRules_lemma_M_prime_hypothesis
import Theorems.hex_79.hex_10.Thm_Formalism_MainNotions_VanishingOnXAndXPlusMass_lemma_M_prime_hypothesis
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SchurRelationsDiscreteSeries
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Formalism.MainNotions.UniformConstantsAndStatements ValuativeRel IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.SchurRelationsDiscreteSeries
theorem _root_.solution (g : Given) (hWe : LocalBesselAndTopKernel.AdmittedWeylDimension) {C Cb Ce CS : ℝ} (hle : CS + Cb ≤ C)
    (hS : OwnEv Fm fun C' Cl x i => UnitaryVolumeMass.stSchur (Fm.D x i) (Fm.L x i) C' Cl g.Cg g.cb g.Cu g.cT g.CT g.C0 0 CS)
    (hM : OwnEv Fm fun C' Cl x i => MainCount (Fm.D x i) (Fm.L x i) (g.wth C' Cl) C Cb Ce) :
    PX.MainF Fm g C Ce := by
  obtain ⟨x1, h1⟩ := hS
  obtain ⟨x2, h2⟩ := hM
  exact ⟨max x1 x2, fun x hx i => lemma_M_prime_hypothesis hWe (h1 x (le_trans (le_max_left _ _) hx) i)
    (h2 x (le_trans (le_max_right _ _) hx) i) hle⟩
end Formalism.MainNotions.SchurRelationsDiscreteSeries
