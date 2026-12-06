-- Prove2me | Definitions.hex_6e.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceDeterminantPowerMulNeZeroExpStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceDeterminantPowerMulNeZeroExpStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T19:03:52.761317+00:00
-- url     : https://prove2.me/theorems/6eb420cf-b750-5970-a560-3eea479973f1
-- title:
--   Real Place Determinant Power Mul Ne Zero Exp Statement
-- statement:
--   Definitions and structural lemmas for Real Place Determinant Power Mul Ne Zero Exp Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealPlaceDeterminantPowerMulNeZeroExpStatement.lean

import Mathlib
import Definitions.hex_55.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceDeterminantPowerMulNeZeroExp
import Mathlib
import Definitions.hex_34.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ApplyMulTorProd
import Definitions.hex_23.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinearStatement
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar


