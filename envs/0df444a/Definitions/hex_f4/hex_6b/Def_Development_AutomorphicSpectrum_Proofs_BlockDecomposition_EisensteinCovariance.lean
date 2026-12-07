-- Prove2me | Definitions.hex_f4.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCovariance
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCovariance
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:18:18.97713+00:00
-- url     : https://prove2.me/theorems/f46b8c81-d2c4-50c2-bd0e-421405c76d3f
-- title:
--   Eisenstein Covariance
-- statement:
--   Definitions and structural lemmas for Eisenstein Covariance, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinCovariance.lean

import Mathlib
import Definitions.hex_98.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMatrixMul
import Definitions.hex_88.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationCovarianceLevi
import Definitions.hex_57.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceInnerMul
import Definitions.hex_de.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HalfTrAddSwap
import Definitions.hex_ab.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatImpliesFieldGeneration
import Definitions.hex_c1.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalGroupInductionGenerators
import Definitions.hex_b1.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBruhatDecomposition
import Definitions.hex_f3.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinRationalPoints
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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisCovar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.EisCovar
end GlobalTheory.CompanionTheory.EisCovar


