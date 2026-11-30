-- Prove2me | Definitions.hex_24.hex_fe.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLe
-- name    : Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLe
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T10:06:44.42242+00:00
-- url     : https://prove2.me/theorems/24fe434c-3c5c-50d2-a9d0-a1eb1e65c6d2
-- title:
--   DIVfrom GLe
-- statement:
--   Definitions and structural lemmas for DIVfrom GLe, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLe.lean

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV
def RankHyp (D : D7) : Prop :=
  StandardLattice.GBig D ∧ (∀ i, StandardLattice.SplitsF D (D.host.g i)) ∧
    ∀ u : D.what₂.Word, StandardLattice.SplitsF D (D.mem u).A.T ∧ StandardLattice.Mu0Tie D u
def CountTie (D : D7) : Prop :=
  (∀ u, ((D.mem u).A.duStar : ℝ) = StandardLattice.duStarU D u) ∧ D.what₂.Dstar = StandardLattice.DstarD D
end Formalism.MainNotions.J


