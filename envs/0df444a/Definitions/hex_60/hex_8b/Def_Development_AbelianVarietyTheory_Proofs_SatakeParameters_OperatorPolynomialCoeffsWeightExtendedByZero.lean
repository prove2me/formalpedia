-- Prove2me | Definitions.hex_60.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorPolynomialCoeffsWeightExtendedByZero
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorPolynomialCoeffsWeightExtendedByZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:14:36.976451+00:00
-- url     : https://prove2.me/theorems/608b6617-ab6d-5901-960a-e370a2576eae
-- title:
--   Operator Polynomial Coeffs Weight Extended By Zero
-- statement:
--   Definitions and structural lemmas for Operator Polynomial Coeffs Weight Extended By Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OperatorPolynomialCoeffsWeightExtendedByZero.lean

import Mathlib
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TwV.DelA
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MvPolynomial
end GlobalTheory.TwV.DelA
end


