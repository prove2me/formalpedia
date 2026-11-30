-- Prove2me | Definitions.hex_a7.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasMOfCont
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasMOfCont
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T19:14:47.895121+00:00
-- url     : https://prove2.me/theorems/a723a880-4fb0-5bb0-8f3e-0245a8716f41
-- title:
--   Meas MOf Cont
-- statement:
--   Definitions and structural lemmas for Meas MOf Cont, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeasMOfCont.lean

import Definitions.hex_ae.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatExtMulVec
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.MM
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {X : Type*} [MeasurableSpace X] {n : ℕ}
def MeasM (A : X → Matrix (Fin n) (Fin n) ℂ) : Prop := Measurable fun x => (Matrix.of.symm (A x) : Fin n → Fin n → ℂ)
variable {k r : ℕ}
end
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.MM


