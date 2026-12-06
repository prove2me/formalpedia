-- Prove2me | Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDeterminantSmulStandardBasisInverseFramesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDeterminantSmulStandardBasisInverseFramesStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:58:24.855192+00:00
-- url     : https://prove2.me/theorems/0d721702-2fcd-50d1-8d90-4e0f96c2e6ee
-- title:
--   Gram Determinant Smul Standard Basis Inverse Frames Statement
-- statement:
--   Definitions and structural lemmas for Gram Determinant Smul Standard Basis Inverse Frames Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDeterminantSmulStandardBasisInverseFramesStatement.lean

import Mathlib
import Definitions.hex_5c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDeterminantSmulStandardBasisInverseFrames
import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_79.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeDeterminantLineTwoHermitianLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix


