-- Prove2me | Definitions.hex_f4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormDerivationGeneratorsEqOneAtSite
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormDerivationGeneratorsEqOneAtSite
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-17T22:41:26.038806+00:00
-- url     : https://prove2.me/theorems/f4940664-4607-5df4-9358-86a15ae135c7
-- title:
--   Norm Derivation Generators Eq One At Site
-- statement:
--   Definitions and structural lemmas for Norm Derivation Generators Eq One At Site, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormDerivationGeneratorsEqOneAtSite.lean

import Mathlib
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_a0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPadicEmbeddingLeOneOfMemInverseHalfDifferent
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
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


