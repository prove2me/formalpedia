-- Prove2me | Definitions.hex_d7.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousDerivFamily
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousDerivFamily
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T16:44:31.584336+00:00
-- url     : https://prove2.me/theorems/d72872b2-fc16-5468-8cd2-b8427876f935
-- title:
--   Continuous Deriv Family
-- statement:
--   Definitions and structural lemmas for Continuous Deriv Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousDerivFamily.lean

import Mathlib
import Definitions.hex_f9.hex_78.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_EisensteinGrowthForms_LocFinType
import Definitions.hex_77.hex_44.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EisCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.WeakHolo
open Metric Set Filter Topology Complex Real
end GlobalTheory.CompanionTheory.WeakHolo
namespace GlobalTheory.CompanionTheory.WeakHolo
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl SiegelEisensteinSeries
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
end GlobalTheory.CompanionTheory.WeakHolo
end


