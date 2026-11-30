-- Prove2me | Definitions.hex_bb.hex_ec.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FockZeroRight
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FockZeroRight
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:31:37.177939+00:00
-- url     : https://prove2.me/theorems/bbece38d-93c4-598b-9185-1b8d95204d3d
-- title:
--   Fock Zero Right
-- statement:
--   Definitions and structural lemmas for Fock Zero Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FockZeroRight.lean

import Definitions.hex_7a.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PartnersFactorsOfKernelSmith
import Definitions.hex_10.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SmithPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
section Gen
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end Gen
def BlockFGAt : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p r : ℕ) [NeZero r] (s : ℕ) (S : SegData s)
    (aTop : Fin s → ℕ) (aPlus : ℕ) (m : ℝ) (b : SegBlock s r) (w : O), Irreducible w → w ^ 2 = (p : O) →
    Module.Finite O (blockLat O p r S aTop aPlus m b)
end Formalism.MainNotions.ColumnSystems.Pf


