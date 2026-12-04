-- Prove2me | Definitions.hex_5b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralJetsNormalisedThetaTranslatesAwayDiscStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralJetsNormalisedThetaTranslatesAwayDiscStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:52:27.834612+00:00
-- url     : https://prove2.me/theorems/5bfcdd78-9141-5128-82c4-8f186cc61ba1
-- title:
--   Integral Jets Normalised Theta Translates Away Disc Statement
-- statement:
--   Definitions and structural lemmas for Integral Jets Normalised Theta Translates Away Disc Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralJetsNormalisedThetaTranslatesAwayDiscStatement.lean

import Mathlib
import Definitions.hex_a4.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralJetsNormalisedThetaTranslatesAwayDisc
import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)


