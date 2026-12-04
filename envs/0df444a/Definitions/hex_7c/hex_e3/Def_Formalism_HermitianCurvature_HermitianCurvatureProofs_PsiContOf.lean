-- Prove2me | Definitions.hex_7c.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiContOf
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiContOf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T19:11:05.932246+00:00
-- url     : https://prove2.me/theorems/7ce3b933-224d-5ac0-92ee-f33478d955be
-- title:
--   Psi Cont Of
-- statement:
--   Definitions and structural lemmas for Psi Cont Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PsiContOf.lean

import Definitions.hex_1d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
namespace Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra


