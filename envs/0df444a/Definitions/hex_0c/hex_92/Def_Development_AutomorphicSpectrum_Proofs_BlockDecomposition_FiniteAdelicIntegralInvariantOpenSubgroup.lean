-- Prove2me | Definitions.hex_0c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteAdelicIntegralInvariantOpenSubgroup
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteAdelicIntegralInvariantOpenSubgroup
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T15:43:27.963272+00:00
-- url     : https://prove2.me/theorems/0c924bab-4fea-5dc4-87f0-abcb30d924cf
-- title:
--   Finite Adelic Integral Invariant Open Subgroup
-- statement:
--   Definitions and structural lemmas for Finite Adelic Integral Invariant Open Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteAdelicIntegralInvariantOpenSubgroup.lean

import Mathlib
import Definitions.hex_fa.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaPartD
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_d6.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermInf
import Definitions.hex_7a.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermOf
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_8f.hex_4c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqOneOfPowNear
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
open scoped Topology
noncomputable section
namespace GlobalTheory.CompanionTheory.SiegelND.Integ.Period
def HasCO (G : Type) [AddGroup G] [TopologicalSpace G] : Prop :=
  ∀ W ∈ 𝓝 (0 : G), ∃ P : AddSubgroup G, IsOpen (P : Set G) ∧ IsCompact (P : Set G) ∧ (P : Set G) ⊆ W
end GlobalTheory.CompanionTheory.SiegelND.Integ.Period
namespace GlobalTheory.CompanionTheory.SiegelND.Integ.Period
end GlobalTheory.CompanionTheory.SiegelND.Integ.Period
namespace GlobalTheory.CompanionTheory.SiegelND.Integ.Period
end GlobalTheory.CompanionTheory.SiegelND.Integ.Period


