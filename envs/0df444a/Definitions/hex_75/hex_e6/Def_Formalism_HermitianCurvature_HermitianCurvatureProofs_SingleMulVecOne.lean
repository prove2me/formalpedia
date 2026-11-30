-- Prove2me | Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T05:12:50.299428+00:00
-- url     : https://prove2.me/theorems/75e61188-34fb-5e73-aef2-8161379c798b
-- title:
--   Single Mul Vec One
-- statement:
--   Definitions and structural lemmas for Single Mul Vec One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SingleMulVecOne.lean

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_6a.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_UnitaryOfBlockWMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
namespace Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace QrCap
variable {k r : ℕ}
def fr (k r : ℕ) (g : Mx k r) : Fin k → Fin (2 * r + k + 1) → ℂ := fun a => g *ᵥ bvec (wI k r a.castSucc)
section Frame
variable {z : Fin (2 * r + k + 1) → ℂ} {g : Mx k r}
end Frame
def Dg (θ : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal fun a => Complex.exp ((θ a : ℂ) * Complex.I)
def dθ (k r : ℕ) (θ : Fin k → ℝ) (i : Fin (2 * r + k + 1)) : ℂ :=
  if h : r ≤ i.val ∧ i.val < r + k then (θ ⟨i.val - r, by omega⟩ : ℂ) * Complex.I else 0
end QrCap
end Formalism.FourierDecayAlt.P


