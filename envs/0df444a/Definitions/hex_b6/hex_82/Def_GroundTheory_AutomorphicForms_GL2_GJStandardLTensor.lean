-- Prove2me | Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
-- name    : GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T20:46:09.740644+00:00
-- url     : https://prove2.me/theorems/b6820200-38cb-5522-865a-a5a1d006eea5
-- title:
--   GJStandard LTensor
-- statement:
--   Definitions and structural lemmas for GJStandard LTensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLTensor.lean

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical nonZeroDivisors
namespace GroundTheory.Automorphic
noncomputable section
namespace GJStandardL
open GodementJacquet GLnLocal GJMatrix GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
def entriesAt (v : HeightOneSpectrum (𝓞 K)) (y : Fin n × Fin n → FiniteAdeleRing (𝓞 K) K) :
    Matrix (Fin n) (Fin n) (v.adicCompletion K) :=
  Matrix.of fun i j ↦ y (i, j) v
def awayBoxN (S : Finset (HeightOneSpectrum (𝓞 K))) : Set (Fin n × Fin n → FiniteAdeleRing (𝓞 K) K) :=
  {y | ∀ ij, ∀ v ∉ S, y ij v ∈ v.adicCompletionIntegers K}
def tensorFin (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℂ)
    (y : Fin n × Fin n → FiniteAdeleRing (𝓞 K) K) : ℂ :=
  ∏ᶠ v, Φ v (entriesAt v y)
end GJStandardL
end
end GroundTheory.Automorphic


