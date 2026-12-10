-- Prove2me | Definitions.hex_91.hex_2c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_Lam1SPderivAndXMulLeAddIndicator
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialSupport_Lam1SPderivAndXMulLeAddIndicator
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T04:50:25.68592+00:00
-- url     : https://prove2.me/theorems/912cec60-e0be-572d-b15f-cdc3a53c8628
-- title:
--   Lam1 SPderiv And XMul Le Add Indicator
-- statement:
--   Definitions and structural lemmas for Lam1 SPderiv And XMul Le Add Indicator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialSupport/Lam1SPderivAndXMulLeAddIndicator.lean

import Definitions.hex_bd.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_SupportSubNuSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.LetterSubstitution
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.PairMembershipBlocks
section TotallyRealRoots
variable {R : Type} [CommRing R] {ι : Type} {n : ℕ} [NeZero n] (LL : Letters ι) (S : Set ι)
end TotallyRealRoots
end Formalism.MainNotions.LetterSubstitution


