-- Prove2me | Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
-- name    : Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T18:20:52.259892+00:00
-- url     : https://prove2.me/theorems/bfea31d3-e7c1-5332-9291-2e2187f4fba3
-- title:
--   Lemma CSharp Odd Unit Inv Holds
-- statement:
--   Definitions and structural lemmas for Lemma CSharp Odd Unit Inv Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpOddUnitInvHolds.lean

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
namespace Formalism.CL
namespace CSharpOdd1
variable {p : ℕ} [hp : Fact p.Prime]
def Zp (p : ℕ) [Fact p.Prime] : Polynomial ℚ_[p] :=
  Polynomial.C ((p : ℚ_[p])⁻¹) * Polynomial.X ^ (p - 1) *
    (Polynomial.X + Polynomial.C (-(p : ℚ_[p])))
end CSharpOdd1
end Formalism.CL


