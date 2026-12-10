-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ColF.colDgY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:13:23.230472+00:00
-- url     : https://prove2.me/submissions/0681acd6-fce2-4b66-9cb4-9faf30b065a3

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_00.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXRen
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_70.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SgKSPowP
import Definitions.hex_6b.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_HomGMonomial
import Theorems.hex_d0.hex_33.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_lamS_ne_endFalse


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
theorem _root_.solution (c : ℤ) (j' : Fin (numSeg X.TT)) : dgCS C0 CE1 CE2 mu X β j ka c (topEnd X j', false) = 0 :=
  Finset.sum_eq_zero fun t _ => if_neg (lamS_ne_endFalse X j t j')
end Formalism.MainNotions.ColumnSystems.Pf.ColF
