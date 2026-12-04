-- Prove2me | Definitions.hex_66.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScaledIntegralHermitianInOpenSubgroup
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScaledIntegralHermitianInOpenSubgroup
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T15:42:00.122592+00:00
-- url     : https://prove2.me/theorems/661f3157-0d55-58b2-89f3-2671f9cdc95c
-- title:
--   Scaled Integral Hermitian In Open Subgroup
-- statement:
--   Definitions and structural lemmas for Scaled Integral Hermitian In Open Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScaledIntegralHermitianInOpenSubgroup.lean

import Mathlib
import Definitions.hex_fa.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaPartD
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_d6.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermInf
import Definitions.hex_7a.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermOf
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Hua
open NumberField
noncomputable section
namespace GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.Commens
open Topology
end GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.Commens
namespace GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.Commens
open Topology
end GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.Commens


