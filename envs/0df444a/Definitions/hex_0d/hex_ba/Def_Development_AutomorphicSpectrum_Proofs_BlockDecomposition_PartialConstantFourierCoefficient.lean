-- Prove2me | Definitions.hex_0d.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantFourierCoefficient
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantFourierCoefficient
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-09T00:26:11.295889+00:00
-- url     : https://prove2.me/theorems/0dba1584-8178-5c8b-a3f3-19180871c993
-- title:
--   Partial Constant Fourier Coefficient
-- statement:
--   Definitions and structural lemmas for Partial Constant Fourier Coefficient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialConstantFourierCoefficient.lean

import Mathlib
import Definitions.hex_51.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeanTransport
import Definitions.hex_3b.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianIntegralBlockFubini
import Definitions.hex_56.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousPartialFourierMeanStatement
import Definitions.hex_da.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodicPartialFourierMeanStatement
import Definitions.hex_4c.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqConstOfFourierCoefficientsZeroStatement
import Definitions.hex_65.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialCoefficientUnipotentMeanStatement
import Definitions.hex_df.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierCoefficientConjugationStatement
import Definitions.hex_d7.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianBlockDiagonalNormalFormStatement
import Definitions.hex_eb.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankDirectSumHermitianLtStatement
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
open GlobalTheory.StdUnn GlobalTheory.StdUnn.Model PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.PcFc
variable {D : D7} {n ρ p : ℕ}
end GlobalTheory.CompanionTheory.PcFc
namespace GlobalTheory.CompanionTheory.PcFc
def zH (D : D7) (p : ℕ) : HermE D p := ⟨0, by
  rw [Matrix.map_zero _ (map_zero _), Matrix.transpose_zero]⟩
end GlobalTheory.CompanionTheory.PcFc


