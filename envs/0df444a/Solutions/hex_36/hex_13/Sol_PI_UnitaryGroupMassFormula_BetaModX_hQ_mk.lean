-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaModX.hQ_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:52:13.496854+00:00
-- url     : https://prove2.me/submissions/03f683fe-d0de-4887-8edf-db70d511bdc1

import Mathlib
import Definitions.hex_22.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_5e.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_MemOrth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaModX
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T' : E}
namespace PI.UnitaryGroupMassFormula.BetaModX
theorem _root_.solution (F' : LFlag S r T') (c : E) (a b : Uo F') :
    hQ F' c (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) = hV F' c a b := rfl
end PI.UnitaryGroupMassFormula.BetaModX
