-- Prove2me | Definitions.hex_6a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEquationHolomorphicLimit
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEquationHolomorphicLimit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-09T19:02:19.162587+00:00
-- url     : https://prove2.me/theorems/6a2dd591-a074-5a93-a1ec-5098e5515fa1
-- title:
--   Exists Affine Equation Holomorphic Limit
-- statement:
--   Definitions and structural lemmas for Exists Affine Equation Holomorphic Limit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAffineEquationHolomorphicLimit.lean

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_0f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemRadicalOfHolomorphicRatioTendstoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
namespace GlobalTheory.ShFam.BdArc
end GlobalTheory.ShFam.BdArc


