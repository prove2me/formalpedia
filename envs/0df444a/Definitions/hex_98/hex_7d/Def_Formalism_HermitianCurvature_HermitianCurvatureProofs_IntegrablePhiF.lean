-- Prove2me | Definitions.hex_98.hex_7d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrablePhiF
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrablePhiF
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-30T16:19:28.830443+00:00
-- url     : https://prove2.me/theorems/987d86ff-de85-5090-bfdb-c935a86647c0
-- title:
--   Integrable Phi F
-- statement:
--   Definitions and structural lemmas for Integrable Phi F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegrablePhiF.lean

import Definitions.hex_15.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiMajNonneg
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
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
def phiF (D : B.RealPlaceData k r Wp Wq) (σ : Mx k r → (H →L[ℂ] H)) (w0 x y : H) (X0 : Wq →L[ℂ] Wp) (γ : Mx k r)
    (q : B.SS k r × Mt k r) : Wq →L[ℂ] Wp :=
  (aInt D.z cStd D.π σ w0 x (Matrix.of q.2) q.1.1).comp
    (X0.comp (bInt D.z' cStd D.π' σ w0 y (Matrix.of q.2) γ q.1.2))
attribute [local instance] B7.properFD
end Formalism.FourierDecayAlt.P.S3dx6


