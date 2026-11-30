-- Prove2me | Definitions.hex_4c.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH2BaseChange
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH2BaseChange
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T16:04:39.085877+00:00
-- url     : https://prove2.me/theorems/4c90cd9d-a704-5bae-85c8-ff143d7108cb
-- title:
--   Structure Sheaf H2 Base Change
-- statement:
--   Definitions and structural lemmas for Structure Sheaf H2 Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/StructureSheafH2BaseChange.lean

import Definitions.hex_b9.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH1BaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
section Map
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (ι : ℚ_[p] →+* KK O)
variable {ι}
end Map
end Formalism.MainNotions.G.SymmetricFormBlocks
end


