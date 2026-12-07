-- Prove2me | Definitions.hex_29.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictionInvariantRationalLeviGL
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictionInvariantRationalLeviGL
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T21:01:09.641585+00:00
-- url     : https://prove2.me/theorems/29ee6838-30d7-5de7-8402-fa26b50dcce4
-- title:
--   Theta Restriction Invariant Rational Levi GL
-- statement:
--   Definitions and structural lemmas for Theta Restriction Invariant Rational Levi GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaRestrictionInvariantRationalLeviGL.lean

import Mathlib
import Definitions.hex_02.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CompatibleThetaRestrictions
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_bf.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictionInvariantRationalLeviScaling
import Definitions.hex_24.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicMatrixQuotientPeriodicIntegralContinuousPa
import Definitions.hex_90.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittSourceMixedCoordHeisenbergRestriction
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
noncomputable section
namespace GlobalTheory.LeviGLRes
local infixl:70 " ⬝ " => HMul.hMul
variable {D : D7}
end GlobalTheory.LeviGLRes
namespace GlobalTheory.LeviGLRes
local infixl:70 " ⬝ " => HMul.hMul
end GlobalTheory.LeviGLRes


