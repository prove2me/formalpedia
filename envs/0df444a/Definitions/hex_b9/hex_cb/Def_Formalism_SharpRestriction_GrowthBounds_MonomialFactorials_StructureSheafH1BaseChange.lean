-- Prove2me | Definitions.hex_b9.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH1BaseChange
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH1BaseChange
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:53:35.932992+00:00
-- url     : https://prove2.me/theorems/b9cbb738-be11-5601-8e6b-8c6cc847a94f
-- title:
--   Structure Sheaf H1 Base Change
-- statement:
--   Definitions and structural lemmas for Structure Sheaf H1 Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/StructureSheafH1BaseChange.lean

import Definitions.hex_e1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundUniformiser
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
section Dual
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ}
  {V : Type} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
end Dual
end Formalism.MainNotions.G.SymmetricFormBlocks
end


