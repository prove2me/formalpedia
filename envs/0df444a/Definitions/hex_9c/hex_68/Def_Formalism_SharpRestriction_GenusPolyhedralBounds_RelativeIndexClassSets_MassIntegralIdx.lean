-- Prove2me | Definitions.hex_9c.hex_68.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralIdx
-- name    : Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralIdx
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T05:32:32.835676+00:00
-- url     : https://prove2.me/theorems/9c684807-96d1-4d6c-8e30-19a9917a1737
-- title:
--   Mass Integral Idx
-- statement:
--   Definitions and structural lemmas for Mass Integral Idx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/MassIntegralIdx.lean

import Definitions.hex_ff.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralStmt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Gaps.MI
open Formalism.MainNotions.Inhab Formalism.BasicNotions Formalism.MainNotions.StandardLattice
section aux
variable {F : Type} [CommRing F] {k : ℕ}
def StrictUp (d : ℕ) (A : Matrix (Fin k) (Fin k) F) : Prop :=
  ∀ i j : Fin k, j.val < i.val + d → A i j = 0
end aux
end Formalism.MainNotions.Gaps.MI


