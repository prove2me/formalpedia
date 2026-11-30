-- Prove2me | Definitions.hex_5f.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CasimirPowerScaledInsertDividedPower
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_CasimirPowerScaledInsertDividedPower
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:31:35.299904+00:00
-- url     : https://prove2.me/theorems/5f278a84-9be2-57fa-8ddb-3ce4182c2da3
-- title:
--   Casimir Power Scaled Insert Divided Power
-- statement:
--   Definitions and structural lemmas for Casimir Power Scaled Insert Divided Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CasimirPowerScaledInsertDividedPower.lean

import Definitions.hex_64.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DegreeZeroWeightsBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
section Alg
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
def singleConjugation (E : GLOps n K V) (c i : Fin n) : Module.End K (Module.End K V) :=
  (LinearMap.mulLeft K (E c i)).comp (LinearMap.mulRight K (E i c))
end Alg
section Alg2
variable {n : ℕ} {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
end Alg2
section Lattice
variable {p : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
end Lattice
end Formalism.MainNotions.G.GLWeightTheory


