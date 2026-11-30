-- Prove2me | Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
-- name    : GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T10:13:31.485155+00:00
-- url     : https://prove2.me/theorems/aa98537d-2363-4404-9ff7-ab214c301959
-- title:
--   Schwartz Bruhat
-- statement:
--   Definitions and structural lemmas for Schwartz Bruhat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhat.lean

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure Filter
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
def schwartzBruhatTensor (φ : 𝓢(mixedSpace K, ℂ)) (g : 𝔸ᶠ[K] → ℂ) : 𝔸[K] → ℂ :=
  fun x ↦ φ (homeomorphMixedSpace K x.1) * g x.2
variable (K) in

def schwartzBruhat : Submodule ℂ (𝔸[K] → ℂ) :=
  Submodule.span ℂ {F | ∃ φ : 𝓢(mixedSpace K, ℂ), ∃ g ∈ finiteSchwartzBruhat K,
    F = schwartzBruhatTensor φ g}
variable (K) in

def adelicFourier (F : 𝔸[K] → ℂ) (y : 𝔸[K]) : ℂ :=
  ∫ x, F x * (adelicChar K (x * y) : ℂ) ∂adeleMeasure K
end
end GroundTheory.Global


