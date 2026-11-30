-- Prove2me | Definitions.hex_69.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BoxAbs
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BoxAbs
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:45:45.805617+00:00
-- url     : https://prove2.me/theorems/69121313-05d1-5ab7-b9a9-9aface262349
-- title:
--   Box Abs
-- statement:
--   Definitions and structural lemmas for Box Abs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/BoxAbs.lean

import Definitions.hex_79.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BoxDefs
import Definitions.hex_b8.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_GLiftToLiftInHAndSurjective
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_c7.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_HhGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.U3
open Matrix IsLocalRing UpperTheory.V.Alg Topology
variable {O : Type} [CommRing O] [IsLocalRing O]
section Tools
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {η : Γ →* ℤˣ} {Ψ : Γ →* Oˣ}
  {R R' R'' : Type} [CommRing R] [Algebra O R] [IsCO O R] [CommRing R'] [Algebra O R'] [IsCO O R']
  [CommRing R''] [Algebra O R''] [IsCO O R'']
end Tools
end UpperTheory.V.U3


