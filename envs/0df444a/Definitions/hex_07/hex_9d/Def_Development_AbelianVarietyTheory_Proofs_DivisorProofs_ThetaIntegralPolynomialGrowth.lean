-- Prove2me | Definitions.hex_07.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralPolynomialGrowth
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralPolynomialGrowth
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:47:36.942152+00:00
-- url     : https://prove2.me/theorems/079dbaa0-8441-59fd-a444-7746fddcdfdb
-- title:
--   Theta Integral Polynomial Growth
-- statement:
--   Definitions and structural lemmas for Theta Integral Polynomial Growth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegralPolynomialGrowth.lean

import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariant
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_39.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralSiegelConeInvModulusLtTopWeil
import Definitions.hex_9e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralFundamentalDomainLeOfMeetsOrbits
import Definitions.hex_56.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeHermitianSignatureStatement
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_cc.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetWittFrameCompactBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct NNReal Matrix ENNReal
open GlobalTheory.WeilM GlobalTheory.ThK
noncomputable section
namespace GlobalTheory.ThKGrowthBd
end GlobalTheory.ThKGrowthBd


