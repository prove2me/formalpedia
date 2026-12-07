-- Prove2me | Definitions.hex_f6.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_RestrT
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_RestrT
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:28.038965+00:00
-- url     : https://prove2.me/theorems/f632b442-0b40-5223-935c-b3960952909b
-- title:
--   Restr T
-- statement:
--   Definitions and structural lemmas for Restr T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/RestrT.lean

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_6b.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_FerreroWashington
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Definitions.hex_22.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_GradedFlagMoves_TameExp
import Definitions.hex_c1.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_GradedFlagMoves_ThetaEx
import Definitions.hex_d6.hex_57.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_GradedFlagMoves_SplitMod
import Definitions.hex_db.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_GradedFlagMoves_UnipPow
import Definitions.hex_96.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_GradedFlagMoves_FlagNew
import Definitions.hex_93.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_GradedFlagMoves_FlagMove
import Definitions.hex_61.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_GradedFlagMoves_MuTriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
section SlopeTestRemainingChoices
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
variable {l : ℕ} [Fact l.Prime] {c : Coef l} {D : Raw Ω c}
end SlopeTestRemainingChoices


