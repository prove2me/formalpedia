-- Prove2me | Definitions.hex_9a.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymDefs
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymDefs
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:48:41.800682+00:00
-- url     : https://prove2.me/theorems/9a7213a8-2f24-5cf4-b57d-5701cb5167d0
-- title:
--   Cut Jf SSym Defs
-- statement:
--   Definitions and structural lemmas for Cut Jf SSym Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJfSSymDefs.lean

import Definitions.hex_81.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSmoothCut
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
noncomputable section
def Xuv (k r : ℕ) (u v : Fin (2 * r + k + 1) → ℂ) : B.Mat k r :=
  vecMulVec u (star (Hpk k r *ᵥ v)) - vecMulVec v (star (Hpk k r *ᵥ u))
end
end Formalism.FourierDecayAlt.P.CutMP.JfS.Sym


