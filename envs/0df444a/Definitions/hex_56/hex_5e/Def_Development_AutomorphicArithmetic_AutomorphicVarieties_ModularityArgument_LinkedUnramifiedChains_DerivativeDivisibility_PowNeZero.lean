-- Prove2me | Definitions.hex_56.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_DerivativeDivisibility_PowNeZero
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_DerivativeDivisibility_PowNeZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T16:25:43.532567+00:00
-- url     : https://prove2.me/theorems/565e7487-553a-5970-9ee7-777633b3bfd9
-- title:
--   Pow Ne Zero
-- statement:
--   Definitions and structural lemmas for Pow Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/DerivativeDivisibility/PowNeZero.lean

import Definitions.hex_1a.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_DerivativeDivisibility_IsLiftMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.overlappingInstances false
noncomputable section
open UpperTheory.V.Alg UpperTheory.V.Fr
namespace UpperTheory.V.J
section Grading
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k] {F : Frame l k} {n : ℕ} {K : Type} [CommRing K]
end Grading
section Der
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Fr.IsCoef l O]
  {F : Fr.Frame l (IsLocalRing.ResidueField O)} {S : Fr.Space O F 3} {ξ : S.R →ₐ[O] O}
end Der
end UpperTheory.V.J
end


