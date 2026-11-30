-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.coeff_succ_X_sub_C_mul_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:35:40.118001+00:00
-- url     : https://prove2.me/submissions/9f8e9657-dbb7-4572-b60b-c6bb23d134c1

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
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution {A : Type*} [Ring A] (x0 : A) (q : A[X]) (a : ℕ) :
    ((X - C x0) * q).coeff (a + 1) = q.coeff a - x0 * q.coeff (a + 1) := by
  rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
end Formalism.CohomologicalDescent.Symmetrization
