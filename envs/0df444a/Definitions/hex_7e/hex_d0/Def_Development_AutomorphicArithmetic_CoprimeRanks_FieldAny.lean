-- Prove2me | Definitions.hex_7e.hex_d0.Def_Development_AutomorphicArithmetic_CoprimeRanks_FieldAny
-- name    : Development_AutomorphicArithmetic_CoprimeRanks_FieldAny
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T20:06:33.858275+00:00
-- url     : https://prove2.me/theorems/7ed0da29-e2f6-5272-97a4-51116c3c9e2b
-- title:
--   Field Any
-- statement:
--   Definitions and structural lemmas for Field Any, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CoprimeRanks/FieldAny.lean

import Definitions.hex_92.hex_b4.Def_Development_AutomorphicArithmetic_CoprimeRanks_SecondSetNoRelation
import Definitions.hex_86.hex_4c.Def_Development_AutomorphicArithmetic_CoprimeRanks_AnyFramewindow
import Definitions.hex_55.hex_a4.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_ExistsHostAxEven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.FrobeniusOrbits Formalism.HC
noncomputable section
namespace HostParam.Seam
variable {M : ℕ} [NeZero M] (Ξ : Subgroup (DirichletCharacter ℂ M))
end HostParam.Seam
end


