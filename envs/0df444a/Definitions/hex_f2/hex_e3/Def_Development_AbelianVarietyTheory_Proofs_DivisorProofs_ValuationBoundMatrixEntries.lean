-- Prove2me | Definitions.hex_f2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationBoundMatrixEntries
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationBoundMatrixEntries
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-17T23:22:00.74849+00:00
-- url     : https://prove2.me/theorems/f2e3d67c-0017-5292-b90a-8ee80025b333
-- title:
--   Valuation Bound Matrix Entries
-- statement:
--   Definitions and structural lemmas for Valuation Bound Matrix Entries, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationBoundMatrixEntries.lean

import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_cc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixNormFirstColumnStatement
import Definitions.hex_7b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixNormInvariantUnimodularStatement
import Definitions.hex_db.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixNormBlockReductionStatement
import Definitions.hex_b2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnimodularToBasisVectorStatement
import Definitions.hex_e2.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnimodularBlockFormStatement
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
set_option autoImplicit false


