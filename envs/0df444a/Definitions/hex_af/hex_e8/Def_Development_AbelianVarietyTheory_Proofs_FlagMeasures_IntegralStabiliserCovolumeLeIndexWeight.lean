-- Prove2me | Definitions.hex_af.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralStabiliserCovolumeLeIndexWeight
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralStabiliserCovolumeLeIndexWeight
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T11:41:22.623425+00:00
-- url     : https://prove2.me/theorems/afe8ac48-3ff3-5f1f-a57c-e966e21a8799
-- title:
--   Integral Stabiliser Covolume Le Index Weight
-- statement:
--   Definitions and structural lemmas for Integral Stabiliser Covolume Le Index Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralStabiliserCovolumeLeIndexWeight.lean

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_e6.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdaptedNormalFormGivesRealNormalFormStatement
import Definitions.hex_46.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticeTermAdaptedNormalFormStatement
import Definitions.hex_65.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHostFieldArithmeticConditionsProofStatement
import Definitions.hex_42.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianStabiliserCovolumeLeStatement
import Definitions.hex_f3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerDilationWeightsDualIsotropicVector
import Definitions.hex_1d.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormStabilizerMeasureEqAnyNormalForm
import Definitions.hex_63.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFundConjAndMeasure
import Definitions.hex_4b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagToFrameOfNonzeroLevelIsotropicEq
import Definitions.hex_1e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPtsEqImage
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFundImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
namespace GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.TypeAsm


