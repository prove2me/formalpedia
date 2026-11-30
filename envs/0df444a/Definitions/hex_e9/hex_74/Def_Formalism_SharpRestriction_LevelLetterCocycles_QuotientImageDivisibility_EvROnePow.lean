-- Prove2me | Definitions.hex_e9.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_EvROnePow
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_EvROnePow
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:30:36.99083+00:00
-- url     : https://prove2.me/theorems/e974c31f-6d47-4d37-a838-b203d33ee5cf
-- title:
--   Ev ROne Pow
-- statement:
--   Definitions and structural lemmas for Ev ROne Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/EvROnePow.lean

import Mathlib
import Definitions.hex_6b.hex_77.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LevBasics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.LB
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.N.Ln03
section SlopeTestRemainingChoices
variable {O : Type} [CommRing O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  (p : ℕ) [Fact p.Prime] (m : ℕ) (hlm : ((p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O)
  {F : Type} [Field F] [Algebra O F]
end SlopeTestRemainingChoices
end Formalism.MainNotions.N.Pv.LocalLengthBound.LB


