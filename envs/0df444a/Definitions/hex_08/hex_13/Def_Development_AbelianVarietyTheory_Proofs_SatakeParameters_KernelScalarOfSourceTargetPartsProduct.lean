-- Prove2me | Definitions.hex_08.hex_13.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelScalarOfSourceTargetPartsProduct
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelScalarOfSourceTargetPartsProduct
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-17T23:49:49.432102+00:00
-- url     : https://prove2.me/theorems/08132cc8-b167-5964-8613-f6eb891dd4cc
-- title:
--   Kernel Scalar Of Source Target Parts Product
-- statement:
--   Definitions and structural lemmas for Kernel Scalar Of Source Target Parts Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelScalarOfSourceTargetPartsProduct.lean

import Mathlib
import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_05.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrameFactorsCancelPPowerOfPairSeriesStatement
import Definitions.hex_ba.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTuplePairScalarEqCharacterProductStatement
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


