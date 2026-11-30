-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaLUniq.GN.Dl_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:42:18.217281+00:00
-- url     : https://prove2.me/submissions/d3be52bf-10a9-4f4f-92dd-0abc4e896a85

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open PI.UnitaryGroupMassFormula.BetaLUniq.GN
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.UnitaryGroupMassFormula.BetaLUniq.GN
theorem _root_.solution {T T' : E} (F : FlagG S r T) (F' : FlagG S r T') :
    Dl F F' r = det ((Zhat F F').submatrix Fin.castSucc Fin.castSucc) := by
  unfold Dl leadMinorE
  rw [dif_pos (Nat.le_succ r)]
  rfl
end PI.UnitaryGroupMassFormula.BetaLUniq.GN
