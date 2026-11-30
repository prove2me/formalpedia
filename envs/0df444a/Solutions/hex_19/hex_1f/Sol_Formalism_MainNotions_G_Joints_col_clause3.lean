-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.col_clause3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:05:26.309782+00:00
-- url     : https://prove2.me/submissions/377b4f00-6581-4ee0-811a-46cc7976c9c6

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_8e.hex_b7.Thm_Formalism_MainNotions_G_Joints_mem_colRange
import Theorems.hex_17.hex_3f.Thm_Formalism_MainNotions_G_Joints_path_step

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
theorem _root_.solution {N r : ℕ} {LL : Letters (Fin N)} {d : Fin N → ℕ} (P : PPath r N LL d) (c : ℤ) (i : Fin N)
    (h : IsUsed P.mu c i) : c ∈ colRange P.mu := by
  obtain ⟨i1, i2, _, hu⟩ := path_step P i
  obtain ⟨a, h1, h2⟩ := (hu c).1 h
  exact mem_colRange P.mu h1 h2
end Formalism.MainNotions.G.Joints
