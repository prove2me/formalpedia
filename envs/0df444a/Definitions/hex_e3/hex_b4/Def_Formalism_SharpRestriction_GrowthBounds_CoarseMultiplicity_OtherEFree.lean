-- Prove2me | Definitions.hex_e3.hex_b4.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_OtherEFree
-- name    : Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_OtherEFree
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:39:53.69008+00:00
-- url     : https://prove2.me/theorems/e3b4d278-8a31-5a83-ba96-3706345b3d47
-- title:
--   Other EFree
-- statement:
--   Definitions and structural lemmas for Other EFree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/OtherEFree.lean

import Definitions.hex_15.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_ChainEmbInj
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
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees
section GlobalTheory
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero (KK O)] {N r : ℕ} [NeZero r]
end GlobalTheory
end Formalism.MainNotions.ColumnSystems.Pf


