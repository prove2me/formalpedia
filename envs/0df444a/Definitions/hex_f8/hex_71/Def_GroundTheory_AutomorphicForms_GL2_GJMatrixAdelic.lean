-- Prove2me | Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
-- name    : GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:15:17.922335+00:00
-- url     : https://prove2.me/theorems/f8710d3c-2f5a-5062-91a1-6f85c8a5ea6e
-- title:
--   GJMatrix Adelic
-- statement:
--   Definitions and structural lemmas for GJMatrix Adelic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixAdelic.lean

import Mathlib
import Definitions.hex_04.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_AdelicFourier2TensorCosetIndicatorAlgebraMap
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Definitions.hex_3f.hex_1a.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure
  Filter
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
  nonZeroDivisors
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
variable (K) in

def adeleMeasurePi : Measure (ι → 𝔸[K]) := Measure.pi fun _ ↦ adeleMeasure K
instance : (adeleMeasurePi K (ι := ι)).IsAddHaarMeasure := by
  unfold adeleMeasurePi; infer_instance
instance : SigmaFinite (adeleMeasurePi K (ι := ι)) := by
  unfold adeleMeasurePi; infer_instance
def infPartPi (x : ι → 𝔸[K]) : ι → mixedSpace K :=
  fun i ↦ homeomorphMixedSpace K (x i).1
def finPartPi (x : ι → 𝔸[K]) : ι → 𝔸ᶠ[K] :=
  fun i ↦ (x i).2
variable (K ι) in

def splitEquivPi : (ι → 𝔸[K]) ≃ᵐ (ι → mixedSpace K) × (ι → 𝔸ᶠ[K]) :=
  (MeasurableEquiv.arrowProdEquivProdArrow (InfiniteAdeleRing K) 𝔸ᶠ[K] ι).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.piCongrRight fun _ ↦ measurableEquivMixedSpace K)
      (MeasurableEquiv.refl _))
def schwartzBruhatTensorPi (φ : 𝓢(ι → mixedSpace K, ℂ)) (g : (ι → 𝔸ᶠ[K]) → ℂ) :
    (ι → 𝔸[K]) → ℂ :=
  fun x ↦ φ (infPartPi x) * g (finPartPi x)
variable (K ι) in

def schwartzBruhatPi : Submodule ℂ ((ι → 𝔸[K]) → ℂ) :=
  Submodule.span ℂ {F | ∃ φ : 𝓢(ι → mixedSpace K, ℂ), ∃ g ∈ finiteSchwartzBruhatPi K,
    F = schwartzBruhatTensorPi φ g}
variable (K) in

def adelicFourierPi (F : (ι → 𝔸[K]) → ℂ) (y : ι → 𝔸[K]) : ℂ :=
  ∫ x, F x * (adelicChar K (∑ i, x i * y i) : ℂ) ∂adeleMeasurePi K
variable (K ι) in

def cosetSpanPi : Submodule ℂ ((ι → 𝔸[K]) → ℂ) :=
  Submodule.span ℂ {F | ∃ (φ : 𝓢(ι → mixedSpace K, ℂ)) (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (b : ι → 𝔸ᶠ[K]), F = schwartzBruhatTensorPi φ (finiteTensor fun i ↦ cosetIndicator J (b i))}
end
end GroundTheory.Automorphic.GJMatrix


