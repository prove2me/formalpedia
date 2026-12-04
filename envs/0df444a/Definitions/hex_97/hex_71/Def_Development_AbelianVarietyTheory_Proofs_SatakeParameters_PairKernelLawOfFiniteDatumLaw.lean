-- Prove2me | Definitions.hex_97.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairKernelLawOfFiniteDatumLaw
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairKernelLawOfFiniteDatumLaw
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:23:37.128644+00:00
-- url     : https://prove2.me/theorems/9771ff02-b8c2-548f-b8ed-a410b7dec370
-- title:
--   Pair Kernel Law Of Finite Datum Law
-- statement:
--   Definitions and structural lemmas for Pair Kernel Law Of Finite Datum Law, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PairKernelLawOfFiniteDatumLaw.lean

import Mathlib
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_05.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FormsAre
import Definitions.hex_00.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThCLeftStab
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_2e.hex_4f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ExistsIntegralMulOrderElement
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_60.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LevelNeQ
import Definitions.hex_b7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnFieldRamificationIdxInEqOneStatement
import Definitions.hex_3d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemberBadPrimesNoConjugatePairStatement
import Definitions.hex_b6.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetUnitaryStabiliserSelfDualLatticeNormOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Forms Formalism.L2.Col Formalism.L2.DIV Formalism.HermitianLatticesTheory GlobalTheory.KerJ NumberField IsDedekindDomain Classical
namespace GlobalTheory.KFiDat
end GlobalTheory.KFiDat


