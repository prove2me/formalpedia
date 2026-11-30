-- Prove2me | Definitions.hex_71.hex_cc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RealQuadraticFormLemma
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RealQuadraticFormLemma
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:09:52.070806+00:00
-- url     : https://prove2.me/theorems/71ccfd3d-c52a-5a62-ab46-cffc5408bfab
-- title:
--   Real Quadratic Form Lemma
-- statement:
--   Definitions and structural lemmas for Real Quadratic Form Lemma, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RealQuadraticFormLemma.lean

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_c9.hex_33.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LatticeFundamentalDomainVolumeStatement
import Definitions.hex_a1.hex_b4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaAverageExpectedCountStatement
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
namespace GlobalTheory.CompanionTheory.SW.CoefTheta
section Series
variable {Ω Z V : Type} [MeasurableSpace Ω] [Countable Z]
variable [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
end Series
section Concrete
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {F : Type} [Field F] [NumberField F]
def ph (ρ : InfinitePlace F → (F →+* ℝ)) (b : F) (x : InfinitePlace F → ℝ) : ℂ :=
  Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * ((∑ w, ρ w b * x w : ℝ) : ℂ))
end Concrete
end GlobalTheory.CompanionTheory.SW.CoefTheta


