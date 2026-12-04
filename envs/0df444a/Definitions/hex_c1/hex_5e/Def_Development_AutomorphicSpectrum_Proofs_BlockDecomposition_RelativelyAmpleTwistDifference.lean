-- Prove2me | Definitions.hex_c1.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativelyAmpleTwistDifference
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativelyAmpleTwistDifference
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T21:10:24.052752+00:00
-- url     : https://prove2.me/theorems/c15e0217-21dc-5518-aba4-9e4192effe72
-- title:
--   Relatively Ample Twist Difference
-- statement:
--   Definitions and structural lemmas for Relatively Ample Twist Difference, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelativelyAmpleTwistDifference.lean

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.FormalAlg
variable {X : Scheme.{0}}
end GlobalTheory.CompanionTheory.FormalAlg


