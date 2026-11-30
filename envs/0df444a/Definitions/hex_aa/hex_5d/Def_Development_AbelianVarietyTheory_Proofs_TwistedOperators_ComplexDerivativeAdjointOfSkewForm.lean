-- Prove2me | Definitions.hex_aa.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ComplexDerivativeAdjointOfSkewForm
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ComplexDerivativeAdjointOfSkewForm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:52:47.811054+00:00
-- url     : https://prove2.me/theorems/aa5dd55f-20d8-5036-9cb2-7aef931c3dbc
-- title:
--   Complex Derivative Adjoint Of Skew Form
-- statement:
--   Definitions and structural lemmas for Complex Derivative Adjoint Of Skew Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ComplexDerivativeAdjointOfSkewForm.lean

import Mathlib
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ConjAtFixedIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
namespace GlobalTheory.RderCAdjoint
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D)
end GlobalTheory.RderCAdjoint
end


