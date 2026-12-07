-- Prove2me | Definitions.hex_01.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedNormSqFourierEqIsotropicMatrixCoeff
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedNormSqFourierEqIsotropicMatrixCoeff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T12:58:54.323938+00:00
-- url     : https://prove2.me/theorems/016cd517-9514-5aac-894f-dd0d4efed572
-- title:
--   Restricted Norm Sq Fourier Eq Isotropic Matrix Coeff
-- statement:
--   Definitions and structural lemmas for Restricted Norm Sq Fourier Eq Isotropic Matrix Coeff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RestrictedNormSqFourierEqIsotropicMatrixCoeff.lean

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_f6.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PhaseApply
import Definitions.hex_bc.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelParsevalThetaInnerProductStatement
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertie
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ResNormFourier
end GlobalTheory.ResNormFourier


