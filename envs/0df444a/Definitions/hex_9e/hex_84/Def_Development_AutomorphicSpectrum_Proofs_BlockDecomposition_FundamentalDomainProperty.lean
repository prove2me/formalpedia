-- Prove2me | Definitions.hex_9e.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainProperty
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainProperty
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T18:07:07.642323+00:00
-- url     : https://prove2.me/theorems/9e84c790-fbeb-5035-9fab-83c7f05aff4b
-- title:
--   Fundamental Domain Property
-- statement:
--   Definitions and structural lemmas for Fundamental Domain Property, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainProperty.lean

import Mathlib
import Definitions.hex_eb.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFiniteParameterProductMeasure
import Definitions.hex_19.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsClopenCompactNbhdZero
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
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.ColumnSplitting.DomProof
section Maj
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def sc (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) : E →L[ℝ] E :=
  ((2 : ℝ) ^ k)⁻¹ • ContinuousLinearMap.id ℝ E
def cf (C : ℕ → ℝ) (k : ℕ) : ℝ := ⨅ N : ℕ, C N * (2 / (2 : ℝ) ^ k) ^ N
end Maj
section MajMain
open scoped ContDiff
end MajMain
end GlobalTheory.CompanionTheory.ColumnSplitting.DomProof
namespace GlobalTheory.CompanionTheory.ColumnSplitting
end GlobalTheory.CompanionTheory.ColumnSplitting
end


