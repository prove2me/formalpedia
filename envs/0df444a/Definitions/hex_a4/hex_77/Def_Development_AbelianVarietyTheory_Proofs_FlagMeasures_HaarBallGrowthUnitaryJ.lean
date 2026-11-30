-- Prove2me | Definitions.hex_a4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarBallGrowthUnitaryJ
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarBallGrowthUnitaryJ
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T05:29:49.805961+00:00
-- url     : https://prove2.me/theorems/a4773a7b-b91c-4757-b0f9-a53a5bb0e9c5
-- title:
--   Haar Ball Growth Unitary J
-- statement:
--   Definitions and structural lemmas for Haar Ball Growth Unitary J, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarBallGrowthUnitaryJ.lean

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_33.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HilbertSchmidtInUJLeOfSignColumnsStatement
import Definitions.hex_cf.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNetCardLeOfSubsetClosedBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count
open scoped InnerProductSpace
namespace GlobalTheory.BallVol
end GlobalTheory.BallVol


