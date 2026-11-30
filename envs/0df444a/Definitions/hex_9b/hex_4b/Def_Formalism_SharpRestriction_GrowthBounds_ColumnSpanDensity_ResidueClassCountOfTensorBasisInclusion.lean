-- Prove2me | Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
-- name    : Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:05:25.776979+00:00
-- url     : https://prove2.me/theorems/9b4bd3e7-decb-56a4-806c-bee2c6647a71
-- title:
--   Residue Class Count Of Tensor Basis Inclusion
-- statement:
--   Definitions and structural lemmas for Residue Class Count Of Tensor Basis Inclusion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ResidueClassCountOfTensorBasisInclusion.lean

import Definitions.hex_46.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_EdgeLatRS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility
section
variable {p n' : ℕ} (R : RS p n') {m : ℕ}
def Elast (lamO : Fin n' → Fin (m + 1) → ℤ) : ℤ := ∑ s, lamAt lamO s (Fin.last m)
end
end Formalism.MainNotions.flipOneThree.Pf
end


