-- Prove2me | Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
-- name    : Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T18:18:12.014809+00:00
-- url     : https://prove2.me/theorems/b1d11da5-4f98-45a1-9cff-d3c927feb340
-- title:
--   Lemma CSharp
-- statement:
--   Definitions and structural lemmas for Lemma CSharp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharp.lean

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
namespace CSharp
variable {p : ℕ} [hp : Fact p.Prime]
def Zp (p : ℕ) [Fact p.Prime] : Polynomial ℚ_[p] :=
  Polynomial.C ((p : ℚ_[p])⁻¹) * Polynomial.X ^ (p - 1) *
    (Polynomial.X + Polynomial.C (-(p : ℚ_[p])))
end CSharp
end Formalism.CL


