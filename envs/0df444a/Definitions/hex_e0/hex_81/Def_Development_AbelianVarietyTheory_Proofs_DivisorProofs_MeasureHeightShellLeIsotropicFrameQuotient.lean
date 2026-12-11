-- Prove2me | Definitions.hex_e0.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureHeightShellLeIsotropicFrameQuotient
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureHeightShellLeIsotropicFrameQuotient
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-11T06:13:52.03016+00:00
-- url     : https://prove2.me/theorems/e081dab0-74d8-5948-a27f-f0e60f7ba676
-- title:
--   Measure Height Shell Le Isotropic Frame Quotient
-- statement:
--   Definitions and structural lemmas for Measure Height Shell Le Isotropic Frame Quotient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasureHeightShellLeIsotropicFrameQuotient.lean

import Mathlib
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_95.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureTranslateShellLeDivModulus
import Definitions.hex_e7.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameUnipotentRadicalClosedFundDomainMassOne
import Definitions.hex_a1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactLevelHeightScalesIsotropicFrameStatement
import Definitions.hex_2e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviCentreFlowWittFrameStatement
import Definitions.hex_53.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviCentreFlowConjScalesHaarIsotropicUnipotentStatement
import Definitions.hex_73.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalIsotropicStabiliserSplitLatticeStatement
import Definitions.hex_f9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightSlabSubsetUnipotentLeviCompactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.ResidueEisenstein
end GlobalTheory.ResidueEisenstein


