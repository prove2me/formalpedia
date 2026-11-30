-- Prove2me | Definitions.hex_89.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SxMuAltInt
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SxMuAltInt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:58:12.678702+00:00
-- url     : https://prove2.me/theorems/89376f59-c0bb-5f6a-bad4-32055fe25792
-- title:
--   Sx Mu Alt Int
-- statement:
--   Definitions and structural lemmas for Sx Mu Alt Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SxMuAltInt.lean

import Definitions.hex_45.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FrobeniusCongruenceWitt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF altF)
open Formalism.InvariantFactorPaths.G7.LogarithmEquivalence (altR)
variable (p : ℕ) [hp : Fact p.Prime] (K' : Type) [Field K'] [Algebra (K0 p) K']
end Formalism.MainNotions.FormalGroupSystem.Pf


