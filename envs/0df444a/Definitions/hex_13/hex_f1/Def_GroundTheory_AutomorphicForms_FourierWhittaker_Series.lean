-- Prove2me | Definitions.hex_13.hex_f1.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Series
-- name    : GroundTheory_AutomorphicForms_FourierWhittaker_Series
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T22:00:46.506461+00:00
-- url     : https://prove2.me/theorems/13f1156d-5b00-5919-a3e6-ccc825cf2725
-- title:
--   Series
-- statement:
--   Definitions and structural lemmas for Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Series.lean

import Mathlib
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain
open scoped NumberField.AdeleRing FourierTransform
namespace GroundTheory.Automorphic
noncomputable section
namespace FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
def pair (ξ : ι → K) (x : ι → 𝔸[K]) : 𝔸[K] := ∑ i, algebraMap K 𝔸[K] (ξ i) * x i
def vecCoeff (f : (ι → 𝔸[K]) → ℂ) (ξ : ι → K) : ℂ :=
  ∫ x in vecDomain K ι, f x * (GroundTheory.Global.adelicChar K (-pair ξ x) : ℂ) ∂vecMeasure K ι
def IsDual (ξ : ι → K) : Prop :=
  ∀ i, algebraMap K (FiniteAdeleRing (𝓞 K) K) (ξ i) ∈ GroundTheory.Global.finiteInvDifferent K
end FourierWhittaker
end
end GroundTheory.Automorphic


