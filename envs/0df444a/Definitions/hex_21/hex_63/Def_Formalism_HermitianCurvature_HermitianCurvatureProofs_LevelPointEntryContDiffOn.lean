-- Prove2me | Definitions.hex_21.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelPointEntryContDiffOn
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelPointEntryContDiffOn
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:22:28.37038+00:00
-- url     : https://prove2.me/theorems/2163ca50-bd93-5443-bf08-6f1b4b3280f8
-- title:
--   Level Point Entry Cont Diff On
-- statement:
--   Definitions and structural lemmas for Level Point Entry Cont Diff On, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelPointEntryContDiffOn.lean

import Definitions.hex_46.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParamCommF
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.WirtingerOperators.XiPf
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
section smooth
variable {j : ℕ}
end smooth
end Formalism.FourierDecayAlt.P.WirtingerOperators.XiPf
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P


