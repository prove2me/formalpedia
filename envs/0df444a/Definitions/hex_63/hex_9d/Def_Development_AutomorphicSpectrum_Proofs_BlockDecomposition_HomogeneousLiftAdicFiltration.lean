-- Prove2me | Definitions.hex_63.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousLiftAdicFiltration
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousLiftAdicFiltration
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T20:57:01.175773+00:00
-- url     : https://prove2.me/theorems/639dae1f-6cec-50d8-8441-d3a98f5666bf
-- title:
--   Homogeneous Lift Adic Filtration
-- statement:
--   Definitions and structural lemmas for Homogeneous Lift Adic Filtration, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HomogeneousLiftAdicFiltration.lean

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
namespace GlobalTheory.CompanionTheory.GE.Tower
variable {R : Type} [CommRing R] {N : ℕ}
end GlobalTheory.CompanionTheory.GE.Tower


