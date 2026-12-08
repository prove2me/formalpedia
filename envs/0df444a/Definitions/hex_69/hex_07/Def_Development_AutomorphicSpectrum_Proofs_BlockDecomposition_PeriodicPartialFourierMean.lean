-- Prove2me | Definitions.hex_69.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodicPartialFourierMean
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodicPartialFourierMean
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T00:10:07.207493+00:00
-- url     : https://prove2.me/theorems/6907458e-a0e2-5915-a5ab-b54b987934ec
-- title:
--   Periodic Partial Fourier Mean
-- statement:
--   Definitions and structural lemmas for Periodic Partial Fourier Mean, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodicPartialFourierMean.lean

import Mathlib
import Definitions.hex_51.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeanTransport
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
open GlobalTheory.StdUnn GlobalTheory.StdUnn.Model PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw GlobalTheory.CompanionTheory.PcFc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.PcFc
variable {D : D7} {n ρ p : ℕ}
end GlobalTheory.CompanionTheory.PcFc


