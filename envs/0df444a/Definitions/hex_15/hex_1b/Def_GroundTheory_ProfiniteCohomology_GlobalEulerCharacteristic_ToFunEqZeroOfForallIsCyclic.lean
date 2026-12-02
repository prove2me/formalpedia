-- Prove2me | Definitions.hex_15.hex_1b.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ToFunEqZeroOfForallIsCyclic
-- name    : GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ToFunEqZeroOfForallIsCyclic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T15:55:10.990133+00:00
-- url     : https://prove2.me/theorems/151be331-0023-5a23-8a40-f35a4e26f4cf
-- title:
--   To Fun Eq Zero Of Forall Is Cyclic
-- statement:
--   Definitions and structural lemmas for To Fun Eq Zero Of Forall Is Cyclic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/ToFunEqZeroOfForallIsCyclic.lean

import Mathlib
import Definitions.hex_5d.hex_22.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Additive
import Definitions.hex_9d.hex_09.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ArtinDefs
import Definitions.hex_f7.hex_5d.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ArtinCount
import Definitions.hex_1e.hex_f7.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_PermLattice
import Definitions.hex_ae.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_OrbitInvariants
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open MulAction Representation
open scoped TensorProduct
universe u
attribute [local instance] QuotientGroup.subsingleton_quotient_top
namespace AdditiveFunction
variable {l : ℕ} {Γ : Type u} [Group Γ] (d : AdditiveFunction.{u} l Γ)
end AdditiveFunction
namespace AdditiveFunction
variable {l : ℕ} {Γ : Type u} [Group Γ] (d : AdditiveFunction.{u} l Γ)
end AdditiveFunction
end GroundTheory.ProfCoh


