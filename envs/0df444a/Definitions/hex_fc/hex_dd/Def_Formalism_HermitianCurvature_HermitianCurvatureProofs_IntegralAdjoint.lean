-- Prove2me | Definitions.hex_fc.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralAdjoint
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralAdjoint
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T16:24:55.925312+00:00
-- url     : https://prove2.me/theorems/fcdd2c82-c72b-4d0b-a64e-c413c33e14af
-- title:
--   Integral Adjoint
-- statement:
--   Definitions and structural lemmas for Integral Adjoint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegralAdjoint.lean

import Definitions.hex_2c.hex_ee.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointOfIso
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
def aInt {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) (σ : Mx k r → (H →L[ℂ] H))
    (w0 a : H) (t : Mx k r) (p : Mt k r × Mt k r) : Wp →L[ℂ] Wp :=
  (psi k r z c (Matrix.of p.2) * ⟪a, σ ((Matrix.of p.1)⁻¹ * (Matrix.of p.2)⁻¹ * t) w0⟫_ℂ) • π (Matrix.of p.1)
def bInt {Wq : Type} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
    (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) (π : Mx k r → (Wq →L[ℂ] Wq)) (σ : Mx k r → (H →L[ℂ] H))
    (w0 y : H) (t γ : Mx k r) (p : Mt k r × Mt k r) : Wq →L[ℂ] Wq :=
  (star (psi k r z c (Matrix.of p.2)) * ⟪w0, σ (t⁻¹ * γ * Matrix.of p.2 * Matrix.of p.1) y⟫_ℂ) •
    π (Matrix.of p.1)⁻¹
end Formalism.FourierDecayAlt.P.S3dx6


