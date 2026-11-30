-- Prove2me | Definitions.hex_59.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FinrankTensor
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FinrankTensor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T09:35:24.440574+00:00
-- url     : https://prove2.me/theorems/59c5b7c4-a5fc-4a2a-b940-d47651086cd8
-- title:
--   Finrank Tensor
-- statement:
--   Definitions and structural lemmas for Finrank Tensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FinrankTensor.lean

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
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
open Formalism.MainNotions.G
def wprod (n : ℕ) (nu : Fin n → ℕ) : ℚ :=
  ∏ i : Fin n, ∏ j : Fin n,
    if i < j then ((nu i : ℚ) - (nu j : ℚ) + (j : ℚ) - (i : ℚ)) / ((j : ℚ) - (i : ℚ)) else 1
end Formalism.MainNotions.ColumnSystems.Pf


