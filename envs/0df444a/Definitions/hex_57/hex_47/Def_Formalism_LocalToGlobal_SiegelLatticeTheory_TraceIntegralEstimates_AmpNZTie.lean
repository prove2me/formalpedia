-- Prove2me | Definitions.hex_57.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpNZTie
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpNZTie
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T13:41:36.484985+00:00
-- url     : https://prove2.me/theorems/5747fa5d-ffa3-54cc-90ca-66edddb353af
-- title:
--   Amp NZTie
-- statement:
--   Definitions and structural lemmas for Amp NZTie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/AmpNZTie.lean

import Definitions.hex_0f.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BetaCut
import Definitions.hex_e6.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTurn
import Definitions.hex_f0.hex_62.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrameBlockSums
import Definitions.hex_84.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_4b.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpBig
import Definitions.hex_9b.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionElement
import Definitions.hex_c8.hex_8d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_SigmaFiniteOfUnfold
import Definitions.hex_53.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PeriodG
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
noncomputable section
namespace Formalism.L2.S.Pv.AmpNZTie
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.FrameBoundFromBesselTorus Formalism.MainNotions.S.Pv.Frames Formalism.MainNotions.S.Pv.LemmaJ
variable {k r : ℕ}
abbrev stdL (L : LocBessel k r) (ka : ℝ) (hka : 0 < ka) : LocBessel k r :=
  trDat (turnL L ka) ka⁻¹ 1 (inv_pos.2 hka) one_pos
abbrev stdF (L : LocBessel k r) (ka : ℝ) (f : Mx k r → (L.Wq →L[ℂ] L.Wp)) : Mx k r → (L.Wq →L[ℂ] L.Wp) :=
  fun x => turnF L ka f (cjI k r ka⁻¹ 1 x)
end Formalism.L2.S.Pv.AmpNZTie


