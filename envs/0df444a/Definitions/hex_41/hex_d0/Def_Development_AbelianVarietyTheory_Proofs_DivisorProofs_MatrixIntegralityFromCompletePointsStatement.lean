-- Prove2me | Definitions.hex_41.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixIntegralityFromCompletePointsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixIntegralityFromCompletePointsStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T00:03:10.675692+00:00
-- url     : https://prove2.me/theorems/41d00ec7-b2c7-5f66-b1be-bf6d627cc28d
-- title:
--   Matrix Integrality From Complete Points Statement
-- statement:
--   Definitions and structural lemmas for Matrix Integrality From Complete Points Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixIntegralityFromCompletePointsStatement.lean

import Mathlib
import Definitions.hex_27.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixIntegralityFromCompletePoints
import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.Vert GlobalTheory.TriFrame GlobalTheory.FlagCell
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)


