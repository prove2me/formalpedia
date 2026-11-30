-- Prove2me | Definitions.hex_8d.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataRank
-- name    : Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataRank
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:09:51.254862+00:00
-- url     : https://prove2.me/theorems/8d5a73ac-5dd5-504e-a023-6866b5774113
-- title:
--   Data Rank
-- statement:
--   Definitions and structural lemmas for Data Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/DataRank.lean

import Definitions.hex_5a.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
section Const
variable (R K : Type) [CommRing R] [Field K] [Algebra R K]
end Const
section Tup
variable {p : ℕ} (G : GAtP p) (h0 : ∀ v, G.P.lam0 v = fun _ _ => 0)
end Tup
end Formalism.MainNotions.G.Inhab
end


