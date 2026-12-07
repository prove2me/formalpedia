-- Prove2me | Definitions.hex_7f.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierJacobiCoefficientOfBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierJacobiCoefficientOfBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:57:16.056259+00:00
-- url     : https://prove2.me/theorems/7f0a123a-dc87-58fc-84d1-a0150f39827a
-- title:
--   Fourier Jacobi Coefficient Of Bound
-- statement:
--   Definitions and structural lemmas for Fourier Jacobi Coefficient Of Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FourierJacobiCoefficientOfBound.lean

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_bc.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCharacterContinuousUnit
import Definitions.hex_52.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CircleZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.CfFJ
open Metric Set
variable {D : D7} {n ρ p : ℕ}
end GlobalTheory.CompanionTheory.CfFJ


