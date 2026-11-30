-- Prove2me | Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
-- name    : GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:22:57.16018+00:00
-- url     : https://prove2.me/theorems/1431e4ad-343f-418d-8ccf-44e4595d5b94
-- title:
--   Euler Factors Fourier Finite
-- statement:
--   Definitions and structural lemmas for Euler Factors Fourier Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierFinite.lean

import Mathlib
import Definitions.hex_d8.hex_ae.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology Filter
  MeasureTheory WithZero
open scoped NumberField.AdeleRing nonZeroDivisors
namespace GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
def differentExp (v : HeightOneSpectrum (𝓞 K)) : ℤ :=
  FractionalIdeal.count K v ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
open IdeleGroup
namespace HeckeCharacter
variable (χ : HeckeCharacter K)
def condExp (v : HeightOneSpectrum (𝓞 K)) : ℤ :=
  FractionalIdeal.count K v (χ.conductor : FractionalIdeal (𝓞 K)⁰ K)
def conductorChar (u : (FiniteAdeleRing (𝓞 K) K)ˣ) : ℂ :=
  ∏ v ∈ χ.conductorPrimes, (χ.localComponent v (finiteComponent v u) : ℂ)
open Classical in

def unitOrOne {F : Type*} [GroupWithZero F] (x : F) : Fˣ :=
  if h : x = 0 then 1 else Units.mk0 x h
end HeckeCharacter
end
end GroundTheory.Global


