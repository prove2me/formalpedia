-- Prove2me | Definitions.hex_10.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLTorus
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLTorus
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T01:02:46.854359+00:00
-- url     : https://prove2.me/theorems/107c458a-2ea4-5b2c-a73b-9095e11b2672
-- title:
--   Cut HLTorus
-- statement:
--   Definitions and structural lemmas for Cut HLTorus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLTorus.lean

import Definitions.hex_6c.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftRuleLevelPoint
import Theorems.hex_82.hex_6f.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M1
import Theorems.hex_a8.hex_ad.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M2
import Theorems.hex_7a.hex_dc.Thm_Formalism_FourierDecayAlt_P_PBH_M1
import Theorems.hex_f7.hex_6c.Thm_Formalism_FourierDecayAlt_P_PBH_M2
import Theorems.hex_a4.hex_57.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_scal
import Theorems.hex_10.hex_e6.Thm_PI_QnCovHatW_scal
import Theorems.hex_3e.hex_11.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_scal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutHL
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.LevelPointCoordinates
section mats
variable {j : ℕ}
end mats
section torus
variable {k r j : ℕ}
def M1 (k r j : ℕ) (hj : j + 1 ≤ r) : B.Mat k r :=
  D.castM (by omega : j + 1 + (r - (j + 1)) = r)
    (U.blk3 0 0 0 0 0 0 (G.wMat (j + 1) * Matrix.single (Fin.last j) (Fin.last j) 1) 0 0)
def M2 (k r j : ℕ) (hj : j + 1 ≤ r) : B.Mat k r :=
  D.castM (by omega : j + 1 + (r - (j + 1)) = r)
    (U.blk3 0 0 (Matrix.single (Fin.last j) (Fin.last j) 1 * G.wMat (j + 1)) 0 0 0 0 0 0)
end torus
section deriv
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r j : ℕ}
end deriv
section scal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end scal
section final
variable {k r j : ℕ}
end final
end Formalism.FourierDecayAlt.P.CutHL


