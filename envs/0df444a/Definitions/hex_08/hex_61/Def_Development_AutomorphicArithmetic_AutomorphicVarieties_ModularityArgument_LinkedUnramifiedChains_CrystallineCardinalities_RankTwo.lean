-- Prove2me | Definitions.hex_08.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_RankTwo
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_RankTwo
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:58:52.344666+00:00
-- url     : https://prove2.me/theorems/08610ac1-18c5-59c2-a7e1-532d0d177664
-- title:
--   Rank Two
-- statement:
--   Definitions and structural lemmas for Rank Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/CrystallineCardinalities/RankTwo.lean

import Definitions.hex_83.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_UnitStep
import Definitions.hex_af.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_OkFin
import Mathlib.Algebra.Module.PID
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V.Z.J
namespace UpperTheory.V.Z.J
def rel {O R : Type} [CommRing O] [CommRing R] [Algebra O R] (ξ : R →ₐ[O] O) (T : Set R) : Submodule O R :=
  Submodule.span O ({x | ∃ a b, x = a * b - (ξ a • b + ξ b • a)} ∪ T)
end UpperTheory.V.Z.J


