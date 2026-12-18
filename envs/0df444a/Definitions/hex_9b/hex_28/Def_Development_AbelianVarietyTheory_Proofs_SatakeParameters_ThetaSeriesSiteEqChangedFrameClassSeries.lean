-- Prove2me | Definitions.hex_9b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSeriesSiteEqChangedFrameClassSeries
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSeriesSiteEqChangedFrameClassSeries
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T00:29:02.53199+00:00
-- url     : https://prove2.me/theorems/9b28a58a-ec0d-580e-a638-0479888d5663
-- title:
--   Theta Series Site Eq Changed Frame Class Series
-- statement:
--   Definitions and structural lemmas for Theta Series Site Eq Changed Frame Class Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaSeriesSiteEqChangedFrameClassSeries.lean

import Mathlib
import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_51.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSeriesPairOfPullbackKernelFunctionStatement
import Definitions.hex_73.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DecompositionUnitaryMulStarEqOneStatement
import Definitions.hex_3d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleKernelEqSmulPullbackClassKernelStatement
import Definitions.hex_91.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteSystemRanksEqDatumRanksStatement
import Definitions.hex_8e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PullbackScalarNeZeroLatticeTuplePairStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelSeries Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwV.DelB TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar


