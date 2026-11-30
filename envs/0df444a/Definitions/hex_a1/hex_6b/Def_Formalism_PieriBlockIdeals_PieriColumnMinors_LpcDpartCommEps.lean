-- Prove2me | Definitions.hex_a1.hex_6b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LpcDpartCommEps
-- name    : Formalism_PieriBlockIdeals_PieriColumnMinors_LpcDpartCommEps
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T06:30:34.336057+00:00
-- url     : https://prove2.me/theorems/a16b8be1-6cb4-4ee0-8732-e9a2dc637ead
-- title:
--   Lpc Dpart Comm Eps
-- statement:
--   Definitions and structural lemmas for Lpc Dpart Comm Eps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LpcDpartCommEps.lean

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.CohomologicalDescent.LP
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
section Gen
variable {A R : Type*} [Ring A] [DecidableEq R]
end Gen
section TensOps
variable (K : Type*) {R P M : Type*} [CommRing K] [AddCommGroup M] [Module K M] [DecidableEq R] [DecidableEq P] {n : ℕ}
def lpc_cnt (j : ℕ) (a : R) (g : Fin n → R × P) : ℕ :=
  ((Finset.univ.filter (fun s : Fin n => s.val < j)).filter (fun s => (g s).1 = a)).card
end TensOps
section Form
variable {K R P M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M] [Module K M]
  [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P] {n : ℕ}
end Form
end Formalism.CohomologicalDescent.LP


