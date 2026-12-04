-- Prove2me | Definitions.hex_c3.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoEigOrth
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoEigOrth
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T03:11:46.827165+00:00
-- url     : https://prove2.me/theorems/c3990799-13ad-5ec2-a1e5-9864f350a58a
-- title:
--   Cut JAPRho Eig Orth
-- statement:
--   Definitions and structural lemmas for Cut JAPRho Eig Orth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoEigOrth.lean

import Definitions.hex_83.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut
open Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
namespace EigenvectorOrthogonality
variable {k r : ℕ}
end EigenvectorOrthogonality
end Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut


