-- Prove2me | Definitions.hex_59.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionRepresentableFiniteFreeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionRepresentableFiniteFreeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:44:27.972679+00:00
-- url     : https://prove2.me/theorems/5960e7fe-8258-50e7-b093-3c0dd8ff2f89
-- title:
--   Torsion Representable Finite Free Statement
-- statement:
--   Definitions and structural lemmas for Torsion Representable Finite Free Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TorsionRepresentableFiniteFreeStatement.lean

import Mathlib
import Definitions.hex_69.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionRepresentableFiniteFree
import Definitions.hex_40.hex_b3.Def_Development_AbelianVarietyTheory_Statements_HeightBoundStatement_HTBoundSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory


