-- Prove2me | Definitions.hex_ef.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalTestFunctionExists
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalTestFunctionExists
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T22:00:44.24634+00:00
-- url     : https://prove2.me/theorems/ef09c999-b94d-5c5d-8286-3c7572cd55db
-- title:
--   Spherical Test Function Exists
-- statement:
--   Definitions and structural lemmas for Spherical Test Function Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalTestFunctionExists.lean

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology NumberField.mixedEmbedding
open scoped NumberField.AdeleRing SchwartzMap ContDiff Classical nonZeroDivisors
namespace GlobalTheory.CompanionTheory.RgEisTestSph
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix PositivityTheory.RgEis
variable {k : Type} [Field k] [NumberField k]
def q₀ (u : mixedSpace k) : ℝ := ∑ w : InfinitePlace k, normAtPlace w u ^ 2
def qI {ι : Type} [Fintype ι] (u : ι → mixedSpace k) : ℝ := ∑ i, q₀ (u i)
def IntF (y : 𝔸ᶠ[k]) : Prop := ∀ v : HeightOneSpectrum (𝓞 k), y v ∈ v.adicCompletionIntegers k
def Hr (c : ℝ) (t : 𝔸[k]) : ℝ :=
  Real.smoothTransition (c - q₀ (homeomorphMixedSpace k t.1)) * if IntF t.2 then 1 else 0
end GlobalTheory.CompanionTheory.RgEisTestSph


