-- Prove2me | Definitions.hex_7d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdinarySelmerVanishesOfDualVanishes
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdinarySelmerVanishesOfDualVanishes
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T18:40:50.662849+00:00
-- url     : https://prove2.me/theorems/7dcf9c4e-344a-53f6-aaae-a60b901127da
-- title:
--   Ordinary Selmer Vanishes Of Dual Vanishes
-- statement:
--   Definitions and structural lemmas for Ordinary Selmer Vanishes Of Dual Vanishes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrdinarySelmerVanishesOfDualVanishes.lean

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualSelmerClassesUnboundedOrderStatement
import Definitions.hex_5b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualSelmerUnboundedOrderNonzeroOrdinaryClassStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
namespace GlobalTheory.Ord2
end GlobalTheory.Ord2


