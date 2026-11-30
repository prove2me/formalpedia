-- Prove2me | Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
-- name    : GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T08:50:42.966499+00:00
-- url     : https://prove2.me/theorems/7788af77-cd0d-47d8-a6cb-e178bb0a0328
-- title:
--   Analytic Hypo Cutoff
-- statement:
--   Definitions and structural lemmas for Analytic Hypo Cutoff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Automorphic.Sobolev
open MeasureTheory
open scoped ContDiff Nat
noncomputable section
section Finite
variable {ι : Type*} [Fintype ι]
end Finite
section L2
variable {n : ℕ}
end L2
section Cutoff
variable {n : ℕ}
end Cutoff
end
end GroundTheory.Automorphic.Sobolev


