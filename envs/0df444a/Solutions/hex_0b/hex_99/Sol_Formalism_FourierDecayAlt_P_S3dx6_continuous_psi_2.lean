-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.S3dx6.continuous_psi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:44:36.940784+00:00
-- url     : https://prove2.me/submissions/fce8acb7-6d2c-454c-88a7-c326a822e88e

import Definitions.hex_15.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiMajNonneg
import Definitions.hex_98.hex_7d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrablePhiF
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
open scoped InnerProductSpace ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3dx6
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
theorem solution (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) :
    Continuous fun g : Mt k r => psi k r z c (Matrix.of g) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold psi; try unfold Matrix.of; first | fun_prop | continuity | measurability | simp_all | aesop)
