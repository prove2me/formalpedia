-- Prove2me | Definitions.hex_02.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SeriesCoefficientsAtKernelSiteOfClassSeries
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_SeriesCoefficientsAtKernelSiteOfClassSeries
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-17T23:17:16.424927+00:00
-- url     : https://prove2.me/theorems/022f9378-ba17-5a22-987a-f6c2d46d81eb
-- title:
--   Series Coefficients At Kernel Site Of Class Series
-- statement:
--   Definitions and structural lemmas for Series Coefficients At Kernel Site Of Class Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SeriesCoefficientsAtKernelSiteOfClassSeries.lean

import Mathlib
import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_30.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffRenamedThetaClassSeriesStatement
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


