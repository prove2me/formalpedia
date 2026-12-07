-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealAdele.isEmpty_isComplex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:04:50.143706+00:00
-- url     : https://prove2.me/submissions/8743f253-fccd-4d55-98ee-be37608de61e

import Definitions.hex_c2.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_GenStable
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurePreservingMixedSpaceReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealAdele
namespace GlobalTheory.CompanionTheory.RealAdele
theorem _root_.solution : IsEmpty {w : InfinitePlace ℚ // w.IsComplex} :=
  ⟨fun a => by
    have h : a.1 = Ad3.GP.wR := Subsingleton.elim _ _
    have h2 := a.2
    rw [h] at h2
    exact InfinitePlace.not_isReal_iff_isComplex.mpr h2 Ad3.GP.wR_isReal⟩
end GlobalTheory.CompanionTheory.RealAdele
