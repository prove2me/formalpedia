-- Prove2me | Definitions.hex_dd.hex_b5.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RowGenDerivative
-- name    : Formalism_PieriBlockIdeals_PieriColumnMinors_RowGenDerivative
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T06:33:23.923628+00:00
-- url     : https://prove2.me/theorems/ddb50ec0-7223-4c0c-9a8a-2fcefe5e267c
-- title:
--   Row Gen Derivative
-- statement:
--   Definitions and structural lemmas for Row Gen Derivative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/RowGenDerivative.lean

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_0f.hex_60.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQHW
import Definitions.hex_36.hex_35.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQWordAdj
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility
def der (r n : ℕ) (a b : Fin r) :
    Derivation ℚ (MvPolynomial (Fin r × Fin n) ℚ) (MvPolynomial (Fin r × Fin n) ℚ) :=
  mkDerivation ℚ fun v => if v.1 = b then X (a, v.2) else 0
end Formalism.CohomologicalDescent.LR


