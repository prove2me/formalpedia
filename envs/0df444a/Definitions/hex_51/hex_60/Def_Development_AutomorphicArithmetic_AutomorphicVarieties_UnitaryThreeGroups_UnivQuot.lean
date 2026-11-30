-- Prove2me | Definitions.hex_51.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_UnivQuot
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_UnivQuot
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:22:37.844868+00:00
-- url     : https://prove2.me/theorems/5160235a-04d9-4f98-9abc-197e9ff06098
-- title:
--   Univ Quot
-- statement:
--   Definitions and structural lemmas for Univ Quot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/UnivQuot.lean

import Definitions.hex_95.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_Rigid0
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.HV
namespace UpperTheory.V.U3
section Quot
variable {O : Type} [CommRing O] [IsLocalRing O] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  {η : Γ →* ℤˣ} {Ψ : Γ →* Oˣ}
end Quot
end UpperTheory.V.U3


