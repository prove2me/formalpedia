-- Prove2me | Definitions.hex_fc.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_WAniso
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_WAniso
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T19:53:07.915436+00:00
-- url     : https://prove2.me/theorems/fcb207cb-a40f-5155-bf4f-1addef4755aa
-- title:
--   WAniso
-- statement:
--   Definitions and structural lemmas for WAniso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/WAniso.lean

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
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
namespace PI.UnitaryGroupMassFormula.BetaLUniq
section SigLemmas
variable {n : Type} [Fintype n] [DecidableEq n]
end SigLemmas
section Emb
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) (τ : E →+* ℂ)
def wa_cv (v : S.V) : Fin S.rank → ℂ := fun i => τ (S.frame.repr v i)
variable {S τ}
end Emb
section D7
open PI.BetaLUniq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end D7
end PI.UnitaryGroupMassFormula.BetaLUniq


