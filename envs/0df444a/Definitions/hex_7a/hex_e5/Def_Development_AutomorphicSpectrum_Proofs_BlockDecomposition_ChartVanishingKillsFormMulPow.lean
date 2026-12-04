-- Prove2me | Definitions.hex_7a.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartVanishingKillsFormMulPow
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartVanishingKillsFormMulPow
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T20:56:05.538728+00:00
-- url     : https://prove2.me/theorems/7ae576b4-c94a-5979-bdbf-0a70adc527b7
-- title:
--   Chart Vanishing Kills Form Mul Pow
-- statement:
--   Definitions and structural lemmas for Chart Vanishing Kills Form Mul Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartVanishingKillsFormMulPow.lean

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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace resG)
open GlobalTheory.ProjSpace (chart formOn ratioOn ratio)
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.CompanionTheory.GE
variable {R : Type} [CommRing R] {N : ℕ}
end GlobalTheory.CompanionTheory.GE


