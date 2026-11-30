-- Prove2me | Definitions.hex_08.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_FSGInt
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_FSGInt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T16:39:09.283838+00:00
-- url     : https://prove2.me/theorems/0869d312-d6c6-5ead-ac44-9c2a5b104d9c
-- title:
--   FSGInt
-- statement:
--   Definitions and structural lemmas for FSGInt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselUnitNorm/BesselNormSteps/BesselLine/FSGInt.lean

import Definitions.hex_6c.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_FSFInt
import Definitions.hex_f6.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_FSFdeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
namespace PI.WBL.FSW
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL
section Lemmas
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp]
def trL : (Wp →L[ℂ] Wp) →L[ℂ] ℂ :=
  ∑ i, (innerSL ℂ (stdOrthonormalBasis ℂ Wp i)).comp (ContinuousLinearMap.apply ℂ Wp (stdOrthonormalBasis ℂ Wp i))
def kap (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) (p : Mt k r × Mt k r) : ℂ :=
  psi k r z c (Matrix.of p.2) * star (trW (π (Matrix.of p.1)⁻¹))
end Lemmas
end PI.WBL.FSW


