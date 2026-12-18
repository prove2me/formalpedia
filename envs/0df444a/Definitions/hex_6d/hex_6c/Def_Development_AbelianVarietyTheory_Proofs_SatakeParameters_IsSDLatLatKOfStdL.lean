-- Prove2me | Definitions.hex_6d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSDLatLatKOfStdL
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSDLatLatKOfStdL
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:29:56.473906+00:00
-- url     : https://prove2.me/theorems/6d6ca645-dedb-5f94-a336-cef2b6fd4466
-- title:
--   Is SDLat Lat KOf Std L
-- statement:
--   Definitions and structural lemmas for Is SDLat Lat KOf Std L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsSDLatLatKOfStdL.lean

import Mathlib
import Definitions.hex_c9.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsOrthCoToLEOfCTMulSelf
import Definitions.hex_bf.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsLatDlOfIsOrthCo
import Definitions.hex_28.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSDLatLatK
import Definitions.hex_4e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsLatAndDlEqOfIsSDLatMvL
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_9a.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaSeriesDataHypothesesBelowMaximalLevel
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_46.hex_a6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FrecAt
import Definitions.hex_52.hex_8b.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_MovDXiAtRecStep
import Definitions.hex_a5.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_LocalClassDataOfTrivialStabilizers
import Definitions.hex_4e.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.KerSelfDual
end GlobalTheory.KerSelfDual


