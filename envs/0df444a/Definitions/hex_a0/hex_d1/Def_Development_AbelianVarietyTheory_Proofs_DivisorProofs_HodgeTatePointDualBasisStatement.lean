-- Prove2me | Definitions.hex_a0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTatePointDualBasisStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTatePointDualBasisStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:13:30.69531+00:00
-- url     : https://prove2.me/theorems/a0d15cee-4f16-50fa-bb0d-2e5cb9eaf692
-- title:
--   Hodge Tate Point Dual Basis Statement
-- statement:
--   Definitions and structural lemmas for Hodge Tate Point Dual Basis Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTatePointDualBasisStatement.lean

import Mathlib
import Definitions.hex_eb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTatePointDualBasis
import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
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
open Classical


