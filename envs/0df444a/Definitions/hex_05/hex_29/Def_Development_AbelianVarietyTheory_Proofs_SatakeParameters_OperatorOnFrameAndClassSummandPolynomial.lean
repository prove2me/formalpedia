-- Prove2me | Definitions.hex_05.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorOnFrameAndClassSummandPolynomial
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorOnFrameAndClassSummandPolynomial
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:13:09.172485+00:00
-- url     : https://prove2.me/theorems/052906c8-e590-5f8f-8665-35ed334ff0f8
-- title:
--   Operator On Frame And Class Summand Polynomial
-- statement:
--   Definitions and structural lemmas for Operator On Frame And Class Summand Polynomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OperatorOnFrameAndClassSummandPolynomial.lean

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
noncomputable section
namespace GlobalTheory.TwV.DelA
open MvPolynomial
end GlobalTheory.TwV.DelA


