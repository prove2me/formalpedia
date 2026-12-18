-- Prove2me | Definitions.hex_34.hex_45.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteContractionIdentityOperatorHalf
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteContractionIdentityOperatorHalf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T01:28:31.039854+00:00
-- url     : https://prove2.me/theorems/3445200f-d206-5cb7-9de5-28f402f78478
-- title:
--   Kernel Site Contraction Identity Operator Half
-- statement:
--   Definitions and structural lemmas for Kernel Site Contraction Identity Operator Half, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteContractionIdentityOperatorHalf.lean

import Mathlib
import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_3a.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContractionIdentityFramesWithOperatorScalarStatement
import Definitions.hex_9b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteFramesAndChangedFramesInvertibleStatement
import Definitions.hex_91.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteSystemRanksEqDatumRanksStatement
import Definitions.hex_5f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SeriesCoefficientsAtKernelSiteOfClassSeriesStatement
import Definitions.hex_0f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSeriesSiteEqChangedFrameClassSeriesStatement
import Definitions.hex_9f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelScalarOfSourceTargetPartsProductStatement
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
namespace GlobalTheory.TwV.DelB
end GlobalTheory.TwV.DelB


