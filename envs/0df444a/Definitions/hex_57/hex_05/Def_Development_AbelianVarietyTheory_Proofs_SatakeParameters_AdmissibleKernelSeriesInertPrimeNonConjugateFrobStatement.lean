-- Prove2me | Definitions.hex_57.hex_05.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdmissibleKernelSeriesInertPrimeNonConjugateFrobStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdmissibleKernelSeriesInertPrimeNonConjugateFrobStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T15:37:12.757709+00:00
-- url     : https://prove2.me/theorems/5705ba48-7bc9-5a87-a82a-ca0fb0334ed2
-- title:
--   Admissible Kernel Series Inert Prime Non Conjugate Frob Statement
-- statement:
--   Definitions and structural lemmas for Admissible Kernel Series Inert Prime Non Conjugate Frob Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdmissibleKernelSeriesInertPrimeNonConjugateFrobStatement.lean

import Mathlib
import Definitions.hex_c7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdmissibleKernelSeriesInertPrimeNonConjugateFrob
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsConstantCoeffOne
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_dc.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlgT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)


