-- Prove2me | Definitions.hex_bb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFactorInvLePowHolomorphicOrbitPeriodBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFactorInvLePowHolomorphicOrbitPeriodBound
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-09T17:52:05.668697+00:00
-- url     : https://prove2.me/theorems/bb3bcb77-1a5a-540c-be11-4971c7c3a3e5
-- title:
--   Norm Factor Inv Le Pow Holomorphic Orbit Period Bound
-- statement:
--   Definitions and structural lemmas for Norm Factor Inv Le Pow Holomorphic Orbit Period Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormFactorInvLePowHolomorphicOrbitPeriodBound.lean

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_97.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodFrameLimitsOfOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt hermC bchar)
open scoped Matrix
namespace GlobalTheory.OrbitNfacTwo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ} (X : Data E N)
end GlobalTheory.OrbitNfacTwo
namespace GlobalTheory
end GlobalTheory


