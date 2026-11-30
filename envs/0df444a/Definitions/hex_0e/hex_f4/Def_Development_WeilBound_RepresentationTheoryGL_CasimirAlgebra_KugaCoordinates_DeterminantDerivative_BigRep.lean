-- Prove2me | Definitions.hex_0e.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_DeterminantDerivative_BigRep
-- name    : Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_DeterminantDerivative_BigRep
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T06:27:29.375119+00:00
-- url     : https://prove2.me/theorems/0ef4bf3b-2bbd-571e-b5d8-de25fe1e714d
-- title:
--   Big Rep
-- statement:
--   Definitions and structural lemmas for Big Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/DeterminantDerivative/BigRep.lean

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_a5.hex_46.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_ProductIdentities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh
namespace PositivityTheory.Rg.Cz.J
section DetDeriv
variable {ι : Type} [Fintype ι] [DecidableEq ι]
end DetDeriv
section
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable {Q : Type} [Fintype Q] [DecidableEq Q]
end
end PositivityTheory.Rg.Cz.J
end


