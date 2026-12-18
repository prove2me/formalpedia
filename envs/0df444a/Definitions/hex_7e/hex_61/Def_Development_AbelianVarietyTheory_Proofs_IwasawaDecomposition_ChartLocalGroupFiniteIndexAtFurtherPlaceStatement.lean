-- Prove2me | Definitions.hex_7e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLocalGroupFiniteIndexAtFurtherPlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLocalGroupFiniteIndexAtFurtherPlaceStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-17T23:47:17.395491+00:00
-- url     : https://prove2.me/theorems/7e610cf8-2af6-5c6b-9f0e-b1ea9b6f32ff
-- title:
--   Chart Local Group Finite Index At Further Place Statement
-- statement:
--   Definitions and structural lemmas for Chart Local Group Finite Index At Further Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartLocalGroupFiniteIndexAtFurtherPlaceStatement.lean

import Mathlib
import Definitions.hex_01.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLocalGroupFiniteIndexAtFurtherPlace
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar


