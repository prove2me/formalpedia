-- Prove2me | Definitions.hex_7b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaModerateGrowthHeight
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaModerateGrowthHeight
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:00:17.599159+00:00
-- url     : https://prove2.me/theorems/7bdf65c9-318f-5b70-a27e-71111a0066d6
-- title:
--   Theta Moderate Growth Height
-- statement:
--   Definitions and structural lemmas for Theta Moderate Growth Height, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaModerateGrowthHeight.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2d.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicThetaSumNormLePolynomialScaleStatement
import Definitions.hex_11.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepRationalSupportCommonDenominatorStatement
import Definitions.hex_ea.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPointwiseArchimedeanDecayBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical
namespace GlobalTheory.ThetaModGrowthPair
end GlobalTheory.ThetaModGrowthPair


