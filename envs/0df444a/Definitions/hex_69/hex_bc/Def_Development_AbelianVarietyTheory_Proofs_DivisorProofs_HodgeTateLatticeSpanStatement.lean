-- Prove2me | Definitions.hex_69.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateLatticeSpanStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateLatticeSpanStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:56:04.883605+00:00
-- url     : https://prove2.me/theorems/69bccb24-014b-54ad-a7bf-8f93bdf074ab
-- title:
--   Hodge Tate Lattice Span Statement
-- statement:
--   Definitions and structural lemmas for Hodge Tate Lattice Span Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateLatticeSpanStatement.lean

import Mathlib
import Definitions.hex_53.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateLatticeSpan
import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteDualNumber
import Definitions.hex_da.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilCharSurjectiveAndMapRangeAl
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete


