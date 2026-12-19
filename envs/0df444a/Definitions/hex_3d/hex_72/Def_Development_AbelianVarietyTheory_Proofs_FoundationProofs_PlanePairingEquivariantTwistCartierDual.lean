-- Prove2me | Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlanePairingEquivariantTwistCartierDual
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlanePairingEquivariantTwistCartierDual
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T14:54:50.059418+00:00
-- url     : https://prove2.me/theorems/3d72dc63-b2ae-5db9-9ea3-854695f1c1d3
-- title:
--   Plane Pairing Equivariant Twist Cartier Dual
-- statement:
--   Definitions and structural lemmas for Plane Pairing Equivariant Twist Cartier Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PlanePairingEquivariantTwistCartierDual.lean

import Mathlib
import Definitions.hex_9e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DvdOfMemIk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq
open scoped Matrix
namespace GlobalTheory.Ord2.SelPerp
variable {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
end GlobalTheory.Ord2.SelPerp


