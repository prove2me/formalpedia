-- Prove2me | Definitions.hex_e1.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnfoldIint
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_UnfoldIint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T08:26:47.610925+00:00
-- url     : https://prove2.me/theorems/e1cd9fce-c95e-5026-9a94-f0dccc69ff3a
-- title:
--   Unfold Iint
-- statement:
--   Definitions and structural lemmas for Unfold Iint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UnfoldIint.lean

import Definitions.hex_bd.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuadInner1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
namespace Formalism.FourierDecayAlt.P.S3dx4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ}
def Iint (A : Formalism.QuantumDeterminants.Mt k r → ℝ≥0∞) (μ : Measure (Formalism.QuantumDeterminants.Mt k r × Formalism.QuantumDeterminants.Mt k r)) (z : Formalism.QuantumDeterminants.Mt k r) :
    ℝ≥0∞ :=
  ∫⁻ p, A (fun i j => (Matrix.of p.1 * Matrix.of p.2 * Matrix.of z) i j) ∂μ
def Aext (e : Mx k r → ℂ) (m : Formalism.QuantumDeterminants.Mt k r) : ℝ≥0∞ := ‖e (Matrix.of m)‖ₑ
end Formalism.FourierDecayAlt.P.S3dx4


