-- Prove2me | Definitions.hex_88.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightPolynomialDivDetPowEqPolyOfBlockMatrices
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightPolynomialDivDetPowEqPolyOfBlockMatrices
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:21:45.58933+00:00
-- url     : https://prove2.me/theorems/885f622a-80b0-52fa-a8cc-704755513897
-- title:
--   Weight Polynomial Div Det Pow Eq Poly Of Block Matrices
-- statement:
--   Definitions and structural lemmas for Weight Polynomial Div Det Pow Eq Poly Of Block Matrices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeightPolynomialDivDetPowEqPolyOfBlockMatrices.lean

import Mathlib
import Definitions.hex_3a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SgRevNeZero
import Definitions.hex_c4.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OddTwistedFrameDetFunctionMulUpperTriangularStatement
import Definitions.hex_bb.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OddTwistedFrameDetFunctionMulDetPowPolynomialStatement
import Definitions.hex_a6.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SharpPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TwV.DelA
end GlobalTheory.TwV.DelA


