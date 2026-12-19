-- Prove2me | Definitions.hex_1a.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_DerivativeDivisibility_IsLiftMap
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_DerivativeDivisibility_IsLiftMap
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T16:09:11.170866+00:00
-- url     : https://prove2.me/theorems/1a699e2e-baca-5701-b30c-d452bcd0a71b
-- title:
--   Is Lift Map
-- statement:
--   Definitions and structural lemmas for Is Lift Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/DerivativeDivisibility/IsLiftMap.lean

import Definitions.hex_c8.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_AbsGood
import Definitions.hex_75.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_DerHom
import Definitions.hex_31.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSqz
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.Fr
namespace UpperTheory.V.J
section Lift
variable {O R C : Type} [CommRing O] [IsLocalRing O] [CommRing R] [Algebra O R] [IsCO O R]
  [CommRing C] [Algebra O C] [IsCO O C]
variable {l : ℕ} [Fact l.Prime] {F : Frame l (ResidueField O)} {n : ℕ}
end Lift
end UpperTheory.V.J
end


