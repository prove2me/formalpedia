-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IntegralPoints.kfOC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:56:55.251852+00:00
-- url     : https://prove2.me/submissions/6c436235-02bd-4a6d-90fa-120a64bcec02

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_93.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralPointsOpenCompact
import Theorems.hex_4e.hex_9e.Thm_GlobalTheory_CompanionTheory_IntegralPoints_isOpen_isCompact_intGL
import Theorems.hex_7a.hex_11.Thm_GlobalTheory_CompanionTheory_IntegralPoints_coe_Kf
import Theorems.hex_e9.hex_6f.Thm_Formalism_MainNotions_Gaps_LevGap_isCompact_intAd
import Theorems.hex_4c.hex_4e.Thm_Formalism_MainNotions_Gaps_LevGap_isOpen_intAd
import Theorems.hex_f1.hex_b2.Thm_Formalism_MainNotions_Gaps_LevGap_t2Space_adeleRing_numberField
import Theorems.hex_be.hex_6e.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_adeleRing_numberField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IntegralPoints
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.IntegralPoints
theorem _root_.solution : PositivityTheory.Rg.BcB.G8.KfOC := by
  intro E _ _ _ n
  haveI : T2Space (FiniteAdeleRing (𝓞 E) E) := Formalism.MainNotions.Gaps.LevGap.t2Space_adeleRing_numberField
  rw [coe_Kf]
  exact isOpen_isCompact_intGL (Formalism.UG.intAd E) Formalism.MainNotions.Gaps.LevGap.isOpen_intAd
    Formalism.MainNotions.Gaps.LevGap.isCompact_intAd n
end GlobalTheory.CompanionTheory.IntegralPoints
