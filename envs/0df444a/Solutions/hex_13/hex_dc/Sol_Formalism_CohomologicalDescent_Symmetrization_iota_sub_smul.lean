-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.iota_sub_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:40:20.061835+00:00
-- url     : https://prove2.me/submissions/b758131a-be12-4ac1-8703-a9653b93dfec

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
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution {k V P R : Type} [Field k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
    [Fintype P] [Fintype R] (S : HidaSetting k V P R) (n : ℕ) (v1 v2 : V) (r : k) (m : Sym (R × P) n) :
    S.iota n (v1 - r • v2) m = S.iota n v1 m - r • S.iota n v2 m := by
  unfold HidaSetting.iota
  rw [map_sub, map_smul, smul_sub, smul_comm]
end Formalism.CohomologicalDescent.Symmetrization
