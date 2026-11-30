-- Prove2me | Definitions.hex_18.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IteratedDerivInnerExpEqWordJetForms
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IteratedDerivInnerExpEqWordJetForms
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:05:36.214526+00:00
-- url     : https://prove2.me/theorems/184a926f-9973-5359-81c1-b2e1ad0be8c0
-- title:
--   Iterated Deriv Inner Exp Eq Word Jet Forms
-- statement:
--   Definitions and structural lemmas for Iterated Deriv Inner Exp Eq Word Jet Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IteratedDerivInnerExpEqWordJetForms.lean

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace GlobalTheory.SphJet.Taylor
variable {n : ℕ}
end GlobalTheory.SphJet.Taylor


