-- Prove2me | Definitions.hex_c9.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution
-- name    : Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-09T20:54:17.447224+00:00
-- url     : https://prove2.me/theorems/c99d0b59-f163-5da7-be36-eac35791cb3f
-- title:
--   Twisted Substitution
-- statement:
--   Definitions and structural lemmas for Twisted Substitution, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution.lean

import Definitions.hex_1d.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear
import Definitions.hex_a8.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Proposition5Gram
import Definitions.hex_37.hex_d1.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_OperatorWeightBoundHolds
import Definitions.hex_eb.hex_49.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemRed
import Definitions.hex_61.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aMonomial
import Definitions.hex_90.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_JointEIntList
import Definitions.hex_df.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TwistedMonomialFiltration_TwistSubXMemSupported
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aGeneratorProducts
import Definitions.hex_d2.hex_17.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_SymGSupport
import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.TestSideCounting
end Formalism.MainNotions.TestSideWords


