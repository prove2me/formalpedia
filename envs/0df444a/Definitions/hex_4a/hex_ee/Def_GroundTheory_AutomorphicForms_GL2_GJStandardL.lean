-- Prove2me | Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
-- name    : GroundTheory_AutomorphicForms_GL2_GJStandardL
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:55:45.190516+00:00
-- url     : https://prove2.me/theorems/4aee16c3-e916-5288-94e4-7fb447396c9d
-- title:
--   GJStandard L
-- statement:
--   Definitions and structural lemmas for GJStandard L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardL.lean

import Mathlib
import Definitions.hex_c7.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEngine
import Definitions.hex_16.hex_45.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDual
import Definitions.hex_dc.hex_bc.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLFourier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal
namespace GroundTheory.Automorphic
noncomputable section
namespace GJStandardL
open GodementJacquet GLnLocal
section Dual
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
  {V : HeightOneSpectrum (𝓞 K) → Type*} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
end Dual
section Pair
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
end Pair
section Unramified
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
def dualPartialL (S : Finset (HeightOneSpectrum (𝓞 K))) {V : HeightOneSpectrum (𝓞 K) → Type*}
    [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    (π : ∀ v, Representation ℂ (GL (Fin n) (v.adicCompletion K)) (V v)) (s : ℂ) : ℂ :=
  ∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
    LFunction (F := (v : HeightOneSpectrum (𝓞 K)).adicCompletion K) (contragredient (π v)) s
end Unramified
section Converges
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
end Converges
section Helpers
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
end Helpers
section Arch
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
end Arch
section NonVanishing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
end NonVanishing
section FE
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
end FE
end GJStandardL
end
end GroundTheory.Automorphic


