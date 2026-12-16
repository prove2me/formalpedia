-- Prove2me | Definitions.hex_75.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealisingPolynomialBlockwiseHomogeneousStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealisingPolynomialBlockwiseHomogeneousStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:07:04.914004+00:00
-- url     : https://prove2.me/theorems/75f067bb-8bde-5478-a0fa-af521a4b8c30
-- title:
--   Realising Polynomial Blockwise Homogeneous Statement
-- statement:
--   Definitions and structural lemmas for Realising Polynomial Blockwise Homogeneous Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RealisingPolynomialBlockwiseHomogeneousStatement.lean

import Mathlib
import Definitions.hex_f8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealisingPolynomialBlockwiseHomogeneous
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


