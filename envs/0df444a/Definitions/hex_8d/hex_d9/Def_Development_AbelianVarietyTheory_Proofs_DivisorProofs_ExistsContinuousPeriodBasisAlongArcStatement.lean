-- Prove2me | Definitions.hex_8d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousPeriodBasisAlongArcStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousPeriodBasisAlongArcStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T02:46:48.208798+00:00
-- url     : https://prove2.me/theorems/8dd97715-f15b-52f6-bd91-9d23fae68eb9
-- title:
--   Exists Continuous Period Basis Along Arc Statement
-- statement:
--   Definitions and structural lemmas for Exists Continuous Period Basis Along Arc Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousPeriodBasisAlongArcStatement.lean

import Mathlib
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousPeriodBasisAlongArc
import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
open scoped CategoryTheory.MonObj


