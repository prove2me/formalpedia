-- Prove2me | Definitions.hex_9e.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_AdOpen
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_AdOpen
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T01:44:26.885592+00:00
-- url     : https://prove2.me/theorems/9eb0a133-cc7d-5b80-88fb-c4688dbcdc32
-- title:
--   Ad Open
-- statement:
--   Definitions and structural lemmas for Ad Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/CrystallineCardinalities/AdOpen.lean

import Definitions.hex_83.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_UnitStep
import Definitions.hex_af.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_OkFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V.Z.J
namespace UpperTheory.V.Z.J.AdjointKernelOpen
variable {l : ℕ} [Fact l.Prime] {κ : Type} [Field κ] {F : Frame l κ} {C : Type} [CommRing C]
end UpperTheory.V.Z.J.AdjointKernelOpen


