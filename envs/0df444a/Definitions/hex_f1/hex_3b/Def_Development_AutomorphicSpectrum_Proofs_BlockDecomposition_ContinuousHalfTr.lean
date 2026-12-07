-- Prove2me | Definitions.hex_f1.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHalfTr
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHalfTr
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T21:24:06.779495+00:00
-- url     : https://prove2.me/theorems/f13b707a-24fd-57b9-a65b-27dbe14209dc
-- title:
--   Continuous Half Tr
-- statement:
--   Definitions and structural lemmas for Continuous Half Tr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousHalfTr.lean

import Mathlib
import Definitions.hex_46.hex_29.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_BigCellDefs
import Definitions.hex_71.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHermPart
import Definitions.hex_d7.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralEqTsumFd
import Definitions.hex_dd.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EqZeroOfFourierCoefficientsVanish
import Definitions.hex_00.hex_ed.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_FdSetIntegralCharEqZero
import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.HermPoisson
variable {D : D7} {r : ℕ}
section Gen
variable {F E A : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [CommRing A] [Algebra F A]
end Gen
def hE (i j : Fin r) (w : AE D) : Mx D r r :=
  Matrix.single j i w + Matrix.single i j (cA D w)
def chi (ψ : AddChar (AF D.host.F) ℂ) (m : Mx D r r) (b : hermA D r) : ℂ :=
  ψ (halfTr (Matrix.trace (HMul.hMul m b.1 : Mx D r r)))
end GlobalTheory.CompanionTheory.HermPoisson


