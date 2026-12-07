-- Prove2me | Definitions.hex_02.hex_3d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_OrderReductionResolution
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_OrderReductionResolution
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T19:02:28.450044+00:00
-- url     : https://prove2.me/theorems/023d8f16-9e20-5df5-b33a-364cc0c928fd
-- title:
--   Order Reduction Resolution
-- statement:
--   Definitions and structural lemmas for Order Reduction Resolution, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MarkedOrderReduction/OrderReductionResolution.lean

import Mathlib
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_30.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderPullback
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_29.hex_13.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_ComapSubschemeIso
import Definitions.hex_4b.hex_ef.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_PrincipalizationCertificate
import Definitions.hex_4c.hex_a5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_ConcatComparisonMap
import Definitions.hex_a3.hex_28.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_GeometryHypotheses
import Definitions.hex_cb.hex_b7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_OrderReductionAlgorithm
import Definitions.hex_2c.hex_49.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_SequencePrefix
import Definitions.hex_05.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_NonMonomialOrderReduction
import Definitions.hex_18.hex_5d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_CompanionIdealReduction
import Definitions.hex_84.hex_51.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_MarkedSchemeWithCenter
import Definitions.hex_a3.hex_b4.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_PrincipalizationCenter
import Definitions.hex_f8.hex_b0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialPrincipalization
import Definitions.hex_95.hex_cb.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_LocallyMonomial
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
structure MonomialPrincipalizationHypotheses (hinv : ComapIsoInvariance.{u}) : Prop where
  cert : ∀ T : MarkedIdealWithBoundary.{u}, MonomialCenter.IsLocallyMonomialTriple T →
    ∀ i < (monomialPrincipalization hinv T).length,
      PrincipalizationCertificate ((monomialPrincipalization hinv T).schemeAt i)
        ((monomialPrincipalization hinv T).projectionToSpec i)
        ((monomialPrincipalization hinv T).ideal i) T.mult
        ((monomialPrincipalization hinv T).boundaryLocus i)
        ((monomialPrincipalization hinv T).center i)
  center_nonempty : ∀ T : MarkedIdealWithBoundary.{u}, MonomialCenter.IsLocallyMonomialTriple T →
    ∀ i < (monomialPrincipalization hinv T).length,
      (((monomialPrincipalization hinv T).center i).support :
        Set ↥((monomialPrincipalization hinv T).schemeAt i)).Nonempty
  resolves : ∀ T : MarkedIdealWithBoundary.{u}, MonomialCenter.IsLocallyMonomialTriple T →
    MarkedSequenceOfBlowups.IsResolution (monomialPrincipalization hinv T)
  trivial_of_coSupport_empty : ∀ T : MarkedIdealWithBoundary.{u}, MonomialCenter.IsLocallyMonomialTriple T →
    orderAtLeastLocus T.ideal T.mult = ∅ → (monomialPrincipalization hinv T).length = 0
abbrev orderReductionMonomialTriple (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (f : PrincipalizationAssignment.{u}) : MarkedIdealWithBoundary.{u} :=
  tripleAtLength T (companionIdealReduction hinv T (principalizationOfDimLe T f))
    ((companionIdealReduction hinv T (principalizationOfDimLe T f)).ideal (companionIdealReduction hinv T (principalizationOfDimLe T f)).length) T.mult
abbrev orderReductionMonomialSequence (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (f : PrincipalizationAssignment.{u}) :
    MarkedBlowupSequenceData
      ((companionIdealReduction hinv T (principalizationOfDimLe T f)).proj (companionIdealReduction hinv T (principalizationOfDimLe T f)).length ≫ T.structMap)
      ((companionIdealReduction hinv T (principalizationOfDimLe T f)).ideal (companionIdealReduction hinv T (principalizationOfDimLe T f)).length) T.mult
      ((companionIdealReduction hinv T (principalizationOfDimLe T f)).boundary (companionIdealReduction hinv T (principalizationOfDimLe T f)).length) :=
  MarkedBlowupSequenceData.ofMarkedSequence (monomialPrincipalization hinv (orderReductionMonomialTriple hinv T f))
end FunctorialResolution.EmbeddedResolution
end


