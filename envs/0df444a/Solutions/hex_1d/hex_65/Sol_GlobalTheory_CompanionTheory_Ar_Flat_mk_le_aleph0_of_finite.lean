-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.mk_le_aleph0_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:20:12.908258+00:00
-- url     : https://prove2.me/submissions/846e540d-2ba9-456a-953a-e6d6deeae828

import Mathlib
import Definitions.hex_9b.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ExtensionEmbeddings_ExtEmb
import Definitions.hex_cc.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FixedByAutomorphismsMemField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Cardinal Polynomial IntermediateField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution (F : IntermediateField ℚ ℂ) (hF : FiniteDimensional ℚ F) :
    Cardinal.mk F ≤ Cardinal.aleph0 := by
  have h := Algebra.IsAlgebraic.cardinalMk_le_max ℚ F
  simpa using h
end GlobalTheory.CompanionTheory.Ar.Flat
