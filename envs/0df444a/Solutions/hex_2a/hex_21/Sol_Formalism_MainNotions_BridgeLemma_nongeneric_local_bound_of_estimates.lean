-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.nongeneric_local_bound_of_estimates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:52:25.609231+00:00
-- url     : https://prove2.me/submissions/0488e6ac-7b7f-4535-85fc-feab55583dbc

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Theorems.hex_47.hex_fe.Thm_Formalism_MainNotions_BridgeLemma_NGAt_of_steps
import Theorems.hex_8e.hex_3b.Thm_Formalism_MainNotions_BridgeLemma_NGAt_of_noTerms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (k r c : ℕ) (C₀ C : ℝ) (hC1 : (gainBoundConstant c C₀ : ℝ) ≤ C) (hC2 : (nongenericConstantNoGain c : ℝ) ≤ C)
    (h : NGStepsAll k r c C₀) : NonGenericAndKTwoTheorems.NonGenericLocalBound k r C := by
  intro F _ _ _ E _ _ _ _ M hOK V _ _ H hrk P hP
  rcases h F E M hOK V H hrk P hP with h0 | ⟨hH, hS, hE⟩
  · exact NGAt_of_noTerms hOK k C h0
  · exact NGAt_of_steps hOK k c C₀ C hH hC1 hC2 (fun R d0 => (hS R d0).1.some) (fun R d0 => (hS R d0).2.1.some)
      (fun R d0 => (hS R d0).2.2.some) hE
end Formalism.MainNotions.BridgeLemma
