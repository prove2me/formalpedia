-- Prove2me | Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTuplePairScalarMemAlgebraicClosure
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTuplePairScalarMemAlgebraicClosure
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-17T22:52:49.39976+00:00
-- url     : https://prove2.me/theorems/b401ada3-8910-5df9-90fa-d2f02e70c350
-- title:
--   Lattice Tuple Pair Scalar Mem Algebraic Closure
-- statement:
--   Definitions and structural lemmas for Lattice Tuple Pair Scalar Mem Algebraic Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeTuplePairScalarMemAlgebraicClosure.lean

import Mathlib
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_60.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChiDetIdAndChiFacAlg
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetUnitaryAdelicPointGramStepNormOne
import Definitions.hex_29.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelLatticeSelfDualEvenRankAtSiteStatement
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


