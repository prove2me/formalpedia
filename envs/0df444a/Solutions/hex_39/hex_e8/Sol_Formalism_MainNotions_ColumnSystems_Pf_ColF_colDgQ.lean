-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ColF.colDgQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:49:06.320724+00:00
-- url     : https://prove2.me/submissions/8024758d-e66a-4c7d-b9d5-fb32dbae95d8

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_00.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXRen
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_70.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SgKSPowP
import Definitions.hex_6b.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_HomGMonomial
import Theorems.hex_80.hex_c0.Thm_Formalism_MainNotions_ColumnSystems_Pf_ColF_sum_lam_le
import Theorems.hex_c7.hex_82.Thm_Formalism_MainNotions_ColumnSystems_Pf_ColF_dgS_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.ColF
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2 Formalism.MainNotions.ColumnSystems.Pf.Col Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} {β : GlobalTheory X} (j : Fin (numSeg X.TT))
  (ka : Fin (2 * segS X.TT j + 1 + 1) → Fin X.m → ℤ)
namespace Formalism.MainNotions.ColumnSystems.Pf.ColF
theorem _root_.solution (hp : 0 < X.p) (h2 : 2 ≤ numSeg X.TT) (hG : segG X.TT j ≤ X.G') (c : ℤ) (l : X.TT × Bool) :
    dgCS C0 CE1 CE2 mu X β j ka c l ≤ X.p ^ X.G' :=
  sum_lam_le j h2 _ _ (fun t => dgS_le j ka hp hG c t) l
end Formalism.MainNotions.ColumnSystems.Pf.ColF
