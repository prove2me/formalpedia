-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.bd_J_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T06:07:33.73851+00:00
-- url     : https://prove2.me/submissions/64d13497-dabe-4ab5-b178-3edc65947738

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_3d.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXCnt
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_5f.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXPH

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
namespace Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
theorem _root_.solution {s r : ℕ} (p : ℕ) (S : SegData s) (aTop : Fin s → ℕ) (aPlus : ℕ) (m : ℝ) (b : SegBlock s r) :
    (blockData p S aTop aPlus m b).T.J (Fin.last S.t) = 2 * s + 1 :=
  dif_neg (lt_irrefl _)
end Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
