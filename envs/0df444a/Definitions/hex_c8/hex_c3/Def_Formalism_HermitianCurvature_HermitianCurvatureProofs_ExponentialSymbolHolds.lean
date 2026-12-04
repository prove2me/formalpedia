-- Prove2me | Definitions.hex_c8.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExponentialSymbolHolds
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_ExponentialSymbolHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:10:54.132994+00:00
-- url     : https://prove2.me/theorems/c8c335d0-972c-58fc-8734-9a679b7098de
-- title:
--   Exponential Symbol Holds
-- statement:
--   Definitions and structural lemmas for Exponential Symbol Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExponentialSymbolHolds.lean

import Definitions.hex_d1.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapRWordsOfParts
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
namespace ExponentialSymbolLetters
variable {k r : ℕ} (τ : B.Mat k r → ℂ) (u s : ℂ)
def phi (t : Polynomial ℂ × List (B.Mat k r)) : ℂ := t.1.eval u * s ^ t.2.length * (t.2.map τ).prod
end ExponentialSymbolLetters
end
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity


