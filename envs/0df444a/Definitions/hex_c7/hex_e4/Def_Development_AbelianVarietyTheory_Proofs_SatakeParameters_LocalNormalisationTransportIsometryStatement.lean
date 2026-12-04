-- Prove2me | Definitions.hex_c7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalNormalisationTransportIsometryStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalNormalisationTransportIsometryStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T21:08:34.48361+00:00
-- url     : https://prove2.me/theorems/c7e4eedf-5312-5c4a-9854-9d47c96a2d0a
-- title:
--   Local Normalisation Transport Isometry Statement
-- statement:
--   Definitions and structural lemmas for Local Normalisation Transport Isometry Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalNormalisationTransportIsometryStatement.lean

import Mathlib
import Definitions.hex_ab.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalNormalisationTransportIsometry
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


