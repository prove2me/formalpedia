-- Prove2me | solution 1 for GlobalTheory.GroupBplus.henselianLocalRing_atPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:07:32.781078+00:00
-- url     : https://prove2.me/submissions/0ec193ec-281b-4800-9b7a-72e51362e2b6

import Mathlib
import Definitions.hex_26.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselianLocalRingOfIsAlgClosed
import Theorems.hex_95.hex_41.Thm_GlobalTheory_GroupBplus_henselianLocalRing_of_isAlgClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.GroupBplus
namespace GlobalTheory.GroupBplus
theorem _root_.solution (A K : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [IsAlgClosed K]
    [Algebra A K] [IsFractionRing A K] (q : Ideal A) [q.IsPrime] : HenselianLocalRing (Localization.AtPrime q) := by
  letI : Algebra (Localization.AtPrime q) K :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ K q.primeCompl (nonZeroDivisors A) q.primeCompl_le_nonZeroDivisors
  haveI : IsScalarTower A (Localization.AtPrime q) K :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ K q.primeCompl (nonZeroDivisors A)
      q.primeCompl_le_nonZeroDivisors
  haveI : IsFractionRing (Localization.AtPrime q) K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl _ K
  haveI : IsIntegrallyClosed (Localization.AtPrime q) :=
    isIntegrallyClosed_of_isLocalization _ q.primeCompl q.primeCompl_le_nonZeroDivisors
  exact henselianLocalRing_of_isAlgClosed _ K
end GlobalTheory.GroupBplus
