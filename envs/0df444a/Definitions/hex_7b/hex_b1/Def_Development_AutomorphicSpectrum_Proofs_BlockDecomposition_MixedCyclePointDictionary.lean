-- Prove2me | Definitions.hex_7b.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCyclePointDictionary
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCyclePointDictionary
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:28:31.289766+00:00
-- url     : https://prove2.me/theorems/7bb1ea83-5fb1-5763-8893-adc7e462e5fe
-- title:
--   Mixed Cycle Point Dictionary
-- statement:
--   Definitions and structural lemmas for Mixed Cycle Point Dictionary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MixedCyclePointDictionary.lean

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_20.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointIdealMultiprojectivePrime
import Definitions.hex_40.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointIdealHorizontalIffCharZero
import Definitions.hex_d9.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureDimIffArithmeticVarietyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsHorizontal charOf)
open GlobalTheory.CompanionTheory.MPDict
namespace GlobalTheory.CompanionTheory.MixZ.PtDictProof
variable {m : ℕ} {n : Fin (m + 1) → ℕ}
end GlobalTheory.CompanionTheory.MixZ.PtDictProof
namespace GlobalTheory.CompanionTheory.MixZ
end GlobalTheory.CompanionTheory.MixZ


