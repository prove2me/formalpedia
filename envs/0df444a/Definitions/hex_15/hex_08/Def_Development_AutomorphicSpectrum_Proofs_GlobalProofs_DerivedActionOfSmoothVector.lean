-- Prove2me | Definitions.hex_15.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVector
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVector
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:29:44.672669+00:00
-- url     : https://prove2.me/theorems/15080685-04bd-5bae-9331-78795a36de24
-- title:
--   Derived Action Of Smooth Vector
-- statement:
--   Definitions and structural lemmas for Derived Action Of Smooth Vector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionOfSmoothVector.lean

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_a8.hex_a7.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GlobalTheory.CompanionTheory.Hypotheses₂.HCA.SmoothDeriv
open scoped Matrix.Norms.Operator
variable {n : ℕ}
def coord : Matrix (Fin n) (Fin n) ℂ →L[ℝ] (Fin n → Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => Matrix.of.symm A
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
end GlobalTheory.CompanionTheory.Hypotheses₂.HCA.SmoothDeriv
namespace GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open SmoothDeriv
end GlobalTheory.CompanionTheory.Hypotheses₂.HCA
end


