-- Prove2me | Definitions.hex_29.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualLatticeResolutionOfIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualLatticeResolutionOfIdentity
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:27:52.288716+00:00
-- url     : https://prove2.me/theorems/298d1941-6264-5dcc-8698-f374a5399059
-- title:
--   Self Dual Lattice Resolution Of Identity
-- statement:
--   Definitions and structural lemmas for Self Dual Lattice Resolution Of Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SelfDualLatticeResolutionOfIdentity.lean

import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCommonDenominator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SelfDualIdDecomp
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end GlobalTheory.SelfDualIdDecomp


