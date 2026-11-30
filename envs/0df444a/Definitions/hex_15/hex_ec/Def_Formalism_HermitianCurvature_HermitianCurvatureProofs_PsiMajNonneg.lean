-- Prove2me | Definitions.hex_15.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiMajNonneg
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiMajNonneg
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:53:01.38205+00:00
-- url     : https://prove2.me/theorems/15ec15cf-a998-5a1d-afd1-0a2fb7261f73
-- title:
--   Psi Maj Nonneg
-- statement:
--   Definitions and structural lemmas for Psi Maj Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PsiMajNonneg.lean

import Definitions.hex_14.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasSgsPow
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
namespace Formalism.FourierDecayAlt.P.S3dx6
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ}
def psiMaj (a : ℝ) (γ : Mx k r) (q : B.SS k r × Mt k r) : ℝ :=
  B.gN ((Matrix.of q.1.1.1)⁻¹ * (Matrix.of q.1.1.2)⁻¹ * Matrix.of q.2) ^ (-a) *
    B.gN ((Matrix.of q.2)⁻¹ * γ * Matrix.of q.1.2.2 * Matrix.of q.1.2.1) ^ (-a)
def gFib (a : ℝ) (G0 : Mx k r) (t : Mt k r) : ℝ :=
  B.gN (Matrix.of t) ^ (-a) * B.gN ((Matrix.of t)⁻¹ * G0) ^ (-a)
end Formalism.FourierDecayAlt.P.S3dx6


