-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.col_clause4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:43:22.20925+00:00
-- url     : https://prove2.me/submissions/72992133-3a45-4e9a-aebf-02338c2fb16a

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_48.hex_0d.Thm_Formalism_MainNotions_G_Joints_column_height_le_used_count

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {N r : ℕ} {LL : Letters (Fin N)} {d : Fin N → ℕ} (P : PPath r N LL d) (c : ℤ)
    (hc : 1 ≤ c) (i : Fin (N + 1)) : P.h i c ≤
      (Finset.univ.filter fun j : Fin N => j.val < i.val ∧ LL.vec j = true ∧ IsUsed P.mu c j).card :=
  column_height_le_used_count P c hc i.val i.2
end Formalism.MainNotions.G.Joints
