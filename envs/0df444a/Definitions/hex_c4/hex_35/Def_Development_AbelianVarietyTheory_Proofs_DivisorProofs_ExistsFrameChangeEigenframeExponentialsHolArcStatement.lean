-- Prove2me | Definitions.hex_c4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameChangeEigenframeExponentialsHolArcStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameChangeEigenframeExponentialsHolArcStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T06:10:20.319866+00:00
-- url     : https://prove2.me/theorems/c4351bc0-ac6f-5619-a866-6335a7d96e07
-- title:
--   Exists Frame Change Eigenframe Exponentials Hol Arc Statement
-- statement:
--   Definitions and structural lemmas for Exists Frame Change Eigenframe Exponentials Hol Arc Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrameChangeEigenframeExponentialsHolArcStatement.lean

import Mathlib
import Definitions.hex_0b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameChangeEigenframeExponentialsHolArc
import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_f0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousLatticeVectorsAlongArc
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


