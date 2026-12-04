-- Prove2me | Definitions.hex_78.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNormedAway
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNormedAway
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:17:16.544222+00:00
-- url     : https://prove2.me/theorems/78ec970a-39cb-5ff1-b3be-536b59ebe7fc
-- title:
--   Exists Normed Away
-- statement:
--   Definitions and structural lemmas for Exists Normed Away, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsNormedAway.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodOfComplete
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.AwayNorm
variable {R N : Type} [CommRing R] [CommRing N] [Algebra R N]
def Dv (R : Type) [CommRing R] [Algebra R N] (u : Nˣ) (x : N) (r : ℤ) : Prop :=
  ∃ y : R, x = ((u ^ r : Nˣ) : N) * algebraMap R N y
end GlobalTheory.AwayNorm


