-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.mem_colRange_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T06:07:50.627568+00:00
-- url     : https://prove2.me/submissions/3f1d4f88-52a8-4a77-8d53-1f3eb020e73e

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_3d.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXCnt
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_91.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSum
import Theorems.hex_89.hex_1d.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_abs_le_colT
import Theorems.hex_e1.hex_b2.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_mem_colRange_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.ColumnSystems.Pf.Col
variable {N K : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
theorem _root_.solution (ka : Fin (N + 1) → Fin K → ℤ) (i i' : Fin (N + 1)) (a : Fin K) (c : ℤ)
    (h1 : ka i a < c) (h2 : c ≤ ka i' a) : c ∈ colRange ka := by
  rw [mem_colRange_iff]
  have e1 := abs_le.1 (abs_le_colT ka i a)
  have e2 := abs_le.1 (abs_le_colT ka i' a)
  constructor <;> omega
end Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
