-- Prove2me | Definitions.hex_0e.hex_9e.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_ResidueSeriesExpansionHolds
-- name    : Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_ResidueSeriesExpansionHolds
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T18:58:48.636434+00:00
-- url     : https://prove2.me/theorems/0e9e0065-754d-5807-81f8-8ce3a8106085
-- title:
--   Residue Series Expansion Holds
-- statement:
--   Definitions and structural lemmas for Residue Series Expansion Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/ResidueSeriesExpansionHolds.lean

import Definitions.hex_ab.hex_37.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_ResidueQuotientHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.N2
section Weight
variable {A : Type} [CommRing A]
def wI (L Q : A) (W e : ℕ) : Ideal A :=
  Ideal.span {z | ∃ a b : ℕ, e ≤ a * W + b ∧ z = L ^ a * Q ^ b}
end Weight
end Formalism.RepresentationBoundsCohomology.N2


