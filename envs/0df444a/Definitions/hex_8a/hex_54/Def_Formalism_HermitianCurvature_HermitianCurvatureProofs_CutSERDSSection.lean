-- Prove2me | Definitions.hex_8a.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSSection
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSSection
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T13:59:07.605539+00:00
-- url     : https://prove2.me/theorems/8a5455e2-c9c6-5800-ac56-09945150aba3
-- title:
--   Cut SERDSSection
-- statement:
--   Definitions and structural lemmas for Cut SERDSSection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSSection.lean

import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Definitions.hex_5a.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDResRad
import Definitions.hex_74.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASecFinal
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
section Gauge
variable {k r : ℕ}
def secGauge (k r : ℕ) (c : Fin r → ℂ) : ℂ := ∏ a : Fin r, ((‖c a‖ ^ (Mdim k r a - 1) : ℝ) : ℂ)
end Gauge
end Formalism.FourierDecayAlt.P.CutSE


