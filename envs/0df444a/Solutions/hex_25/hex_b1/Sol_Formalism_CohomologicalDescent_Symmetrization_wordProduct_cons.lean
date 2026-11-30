-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.wordProduct_cons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:04:12.850552+00:00
-- url     : https://prove2.me/submissions/1c9f6b36-b446-4b52-a8e5-59b54d1067f2

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  (S : HidaSetting k V P R)
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution {n : ℕ} (v : R × P) (g : Fin n → R × P) :
    S.Fw (Fin.cons v g : Fin (n + 1) → R × P) = S.f v * S.Fw g := by
  simp [HidaSetting.Fw, List.ofFn_succ]
end Formalism.CohomologicalDescent.Symmetrization
