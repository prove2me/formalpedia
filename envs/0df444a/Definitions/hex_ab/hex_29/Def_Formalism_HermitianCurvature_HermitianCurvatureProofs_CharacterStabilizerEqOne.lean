-- Prove2me | Definitions.hex_ab.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CharacterStabilizerEqOne
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CharacterStabilizerEqOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T19:13:15.58797+00:00
-- url     : https://prove2.me/theorems/ab2935fc-d0ba-550d-8ea9-d656254cac7f
-- title:
--   Character Stabilizer Eq One
-- statement:
--   Definitions and structural lemmas for Character Stabilizer Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CharacterStabilizerEqOne.lean

import Definitions.hex_5e.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerMatrixRightTranslate
import Definitions.hex_e9.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VecVSplit
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Definitions.hex_b0.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RaisingCompactSupport
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
namespace Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section tools
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
def pL (x : Mt k r × Mt k r) : B.SS k r := (x, (Matrix.of.symm 1, Matrix.of.symm 1))
end tools
end Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral


