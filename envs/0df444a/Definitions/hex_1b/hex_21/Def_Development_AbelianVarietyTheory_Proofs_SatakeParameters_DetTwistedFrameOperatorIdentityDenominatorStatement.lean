-- Prove2me | Definitions.hex_1b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetTwistedFrameOperatorIdentityDenominatorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetTwistedFrameOperatorIdentityDenominatorStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T13:01:10.209702+00:00
-- url     : https://prove2.me/theorems/1b211107-68fa-5f28-849b-8db9d2a5453d
-- title:
--   Det Twisted Frame Operator Identity Denominator Statement
-- statement:
--   Definitions and structural lemmas for Det Twisted Frame Operator Identity Denominator Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DetTwistedFrameOperatorIdentityDenominatorStatement.lean

import Mathlib
import Definitions.hex_62.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetTwistedFrameOperatorIdentityDenominator
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar


