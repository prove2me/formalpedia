-- Prove2me | Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
-- name    : GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T10:21:44.198677+00:00
-- url     : https://prove2.me/theorems/80b21221-17b2-5356-bf7d-9c460fb3b90c
-- title:
--   Global Zeta Finite
-- statement:
--   Definitions and structural lemmas for Global Zeta Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaFinite.lean

import Mathlib
import Definitions.hex_5c.hex_f4.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureCosets
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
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
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing ENNReal NNReal nonZeroDivisors
namespace GroundTheory.Global
noncomputable section
section Invariant
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
end Invariant
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup WithZero
def zetaWeight (σ : ℝ) (n : HeightOneSpectrum (𝓞 K) →₀ ℤ) : ℝ :=
  n.prod fun v k ↦ (Ideal.absNorm v.asIdeal : ℝ) ^ (-(σ * k))
open Classical in

def zetaTerm (L : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (σ : ℝ) (n : HeightOneSpectrum (𝓞 K) →₀ ℤ) : ℝ :=
  if ∀ v, FractionalIdeal.count K v (L : FractionalIdeal (𝓞 K)⁰ K) ≤ n v then zetaWeight σ n
  else 0
def countFinsupp (L : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : HeightOneSpectrum (𝓞 K) →₀ ℤ :=
  Finsupp.ofSupportFinite (fun v ↦ FractionalIdeal.count K v (L : FractionalIdeal (𝓞 K)⁰ K))
    (Filter.eventually_cofinite.1 (FractionalIdeal.finite_factors _))
def idealOfExponents (k : HeightOneSpectrum (𝓞 K) →₀ ℤ) : Ideal (𝓞 K) :=
  k.prod fun v n ↦ v.asIdeal ^ n.toNat
open Classical in

def finiteZetaBound (L : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (σ : ℝ) (b : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    ℝ :=
  if (b : FiniteAdeleRing (𝓞 K) K) ∈ idealFiniteAdeles L then finiteModule (ofFinite b) ^ σ else 0
def fractionalIdealSupUnit (I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 ((I : FractionalIdeal (𝓞 K)⁰ K) ⊔ J) fun h ↦
    I.ne_zero (FractionalIdeal.le_zero_iff.1 (h ▸ le_sup_left))
end
end GroundTheory.Global


