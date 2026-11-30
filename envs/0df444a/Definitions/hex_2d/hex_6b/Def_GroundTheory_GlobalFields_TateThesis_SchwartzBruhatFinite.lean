-- Prove2me | Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
-- name    : GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T09:33:48.616748+00:00
-- url     : https://prove2.me/theorems/2d6b29aa-e09e-56bb-8a25-f332c14e66cc
-- title:
--   Schwartz Bruhat Finite
-- statement:
--   Definitions and structural lemmas for Schwartz Bruhat Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean

import Mathlib
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Measure WithZero
  Topology Filter
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable (K) in

def finiteSchwartzBruhat : Submodule ℂ (𝔸ᶠ[K] → ℂ) where
  carrier := {f | IsLocallyConstant f ∧ HasCompactSupport f}
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c _ hf := ⟨hf.1.comp (c • ·), hf.2.comp_left (smul_zero c)⟩
def cosetIndicator (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a : 𝔸ᶠ[K]) : 𝔸ᶠ[K] → ℂ :=
  (a +ᵥ (idealFiniteAdeles I : Set 𝔸ᶠ[K])).indicator 1
variable (K) in

def finiteFourier (f : 𝔸ᶠ[K] → ℂ) (y : 𝔸ᶠ[K]) : ℂ :=
  ∫ x, f x * (finiteAdelicChar K (x * y) : ℂ) ∂finiteAdeleMeasure K
end
end GroundTheory.Global


