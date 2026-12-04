-- Prove2me | Definitions.hex_1f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalBasisUnitScalarsExistStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalBasisUnitScalarsExistStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:53:43.282905+00:00
-- url     : https://prove2.me/theorems/1fe501f4-28c4-52d5-aebb-1322c1ea8519
-- title:
--   Local Basis Unit Scalars Exist Statement
-- statement:
--   Definitions and structural lemmas for Local Basis Unit Scalars Exist Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalBasisUnitScalarsExistStatement.lean

import Mathlib
import Definitions.hex_ce.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalBasisUnitScalarsExist
import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_75.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementJ
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_a8.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColR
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
open Formalism.MainNotions.G (HH)


