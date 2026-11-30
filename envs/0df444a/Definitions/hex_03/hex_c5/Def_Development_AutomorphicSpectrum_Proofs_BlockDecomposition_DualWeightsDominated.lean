-- Prove2me | Definitions.hex_03.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWeightsDominated
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWeightsDominated
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T18:24:44.103519+00:00
-- url     : https://prove2.me/theorems/03c5b5ca-5766-5d47-9216-4cdd7aad652a
-- title:
--   Dual Weights Dominated
-- statement:
--   Definitions and structural lemmas for Dual Weights Dominated, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualWeightsDominated.lean

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_84.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CPoly
import Definitions.hex_fb.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWeightSpacesSpanStatement
import Definitions.hex_d8.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorCharInjective
import Definitions.hex_6c.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightPolynomialTraceIdentityStatement
import Definitions.hex_c5.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominanceOfWeylCharacterCoeffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCount.Tope
namespace GlobalTheory.CompanionTheory.RealCountG.TopeG
end GlobalTheory.CompanionTheory.RealCountG.TopeG


