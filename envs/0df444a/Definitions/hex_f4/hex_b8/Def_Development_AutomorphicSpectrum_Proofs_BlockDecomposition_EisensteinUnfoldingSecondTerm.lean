-- Prove2me | Definitions.hex_f4.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinUnfoldingSecondTerm
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinUnfoldingSecondTerm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T04:07:39.98448+00:00
-- url     : https://prove2.me/theorems/f4b8f21c-4e71-543c-90a3-901c70cb6bea
-- title:
--   Eisenstein Unfolding Second Term
-- statement:
--   Definitions and structural lemmas for Eisenstein Unfolding Second Term, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinUnfoldingSecondTerm.lean

import Mathlib
import Definitions.hex_af.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColJoinColLColR
import Definitions.hex_e3.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilActionBlockMatrixComponentsStatement
import Definitions.hex_a1.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockWeilActionThetaUnfoldingStatement
import Definitions.hex_02.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzLatticeSumBoundedStatement
import Definitions.hex_2e.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CovolumeOneColumnJoinProductStatement
import Definitions.hex_47.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinHermitianIntegralUnfoldingStatement
import Definitions.hex_9e.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeSumPartialFourierUnfoldingStatement
import Definitions.hex_a2.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCoefficientBlockUnfoldingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisUnfold
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.EisUnfold
end GlobalTheory.CompanionTheory.EisUnfold
end


