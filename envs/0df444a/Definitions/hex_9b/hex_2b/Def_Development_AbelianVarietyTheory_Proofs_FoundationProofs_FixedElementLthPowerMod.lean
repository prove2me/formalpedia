-- Prove2me | Definitions.hex_9b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedElementLthPowerMod
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedElementLthPowerMod
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T15:15:41.919036+00:00
-- url     : https://prove2.me/theorems/9b2be73c-2472-53a3-8aae-18642687dc77
-- title:
--   Fixed Element Lth Power Mod
-- statement:
--   Definitions and structural lemmas for Fixed Element Lth Power Mod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FixedElementLthPowerMod.lean

import Mathlib
import Definitions.hex_80.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCycAlgOfPow
import Definitions.hex_14.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VanishOrdOfKatoUseN
import Definitions.hex_58.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaFixedValuationEqZpowPrimeRatAlgClosure
import Definitions.hex_fc.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowFixedOfAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.RecOne GlobalTheory.AlmostEt
open scoped Matrix NNReal
namespace GlobalTheory.RecOne
open Polynomial IsLocalRing
end GlobalTheory.RecOne


