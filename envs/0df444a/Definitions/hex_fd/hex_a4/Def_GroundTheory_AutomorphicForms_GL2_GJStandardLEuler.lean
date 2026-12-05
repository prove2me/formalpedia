-- Prove2me | Definitions.hex_fd.hex_a4.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEuler
-- name    : GroundTheory_AutomorphicForms_GL2_GJStandardLEuler
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T22:46:56.002132+00:00
-- url     : https://prove2.me/theorems/fda424b0-7316-57a5-9b34-98abcf96d014
-- title:
--   GJStandard LEuler
-- statement:
--   Definitions and structural lemmas for GJStandard LEuler, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLEuler.lean

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp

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
section Local
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
end Local
section Det
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
def adeleToLocal (v : HeightOneSpectrum (𝓞 K)) : 𝔸[K] →+* v.adicCompletion K :=
  (GodementSection.adeleAt v).comp (RingHom.snd _ _)
end Det
section Product
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
def prodConst (ν : Measure (AdelicGLn.AdelicGL K n)) [ν.IsHaarMeasure]
    (μi : Measure (AdelicGLn.InfiniteAdelicGL K n)) [μi.IsHaarMeasure] : ℝ≥0 :=
  Measure.haarScalarFactor (ν.map (AdelicGLn.prodEquiv K n))
    (μi.prod (Measure.haar : Measure (AdelicGLn.FiniteAdelicGL K n)))
end Product
section Finite
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
instance fact_isOpen_integralGL : Fact (∀ v : HeightOneSpectrum (𝓞 K),
    IsOpen (integralGL (v.adicCompletion K) n : Set (GL (Fin n) (v.adicCompletion K)))) :=
  ⟨fun _ ↦ isOpen_integralGL _ n⟩
instance measurableSpace_finRes : MeasurableSpace (Πʳ v : HeightOneSpectrum (𝓞 K),
    [GL (Fin n) (v.adicCompletion K), (integralGL (v.adicCompletion K) n : Set (GL (Fin n) (v.adicCompletion K)))]) :=
  _root_.borel _
instance borelSpace_finRes : BorelSpace (Πʳ v : HeightOneSpectrum (𝓞 K),
    [GL (Fin n) (v.adicCompletion K), (integralGL (v.adicCompletion K) n : Set (GL (Fin n) (v.adicCompletion K)))]) :=
  ⟨rfl⟩
variable (K n) in

def finHaar : Measure (Πʳ v : HeightOneSpectrum (𝓞 K),
    [GL (Fin n) (v.adicCompletion K), (integralGL (v.adicCompletion K) n : Set (GL (Fin n) (v.adicCompletion K)))]) :=
  (Measure.haar : Measure (AdelicGLn.FiniteAdelicGL K n)).map (AdelicGLn.finiteRestrictedEquiv K n)
instance isHaarMeasure_finHaar : (finHaar K n).IsHaarMeasure := by
  unfold finHaar
  infer_instance
variable (K n) in

def finConst : ℝ :=
  (finHaar K n).real {x | ∀ v, x v ∈ integralGL (v.adicCompletion K) n}
end Finite
section ZetaNonvanishing₂
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
  {V : HeightOneSpectrum (𝓞 K) → Type*} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
def localIntegrand (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℂ)
    (π : ∀ v, Representation ℂ (GL (Fin n) (v.adicCompletion K)) (V v)) (ξ : ∀ v, V v)
    (ℓ : ∀ v, Module.Dual ℂ (V v)) (s : ℂ) (v : HeightOneSpectrum (𝓞 K))
    (h : GL (Fin n) (v.adicCompletion K)) : ℂ :=
  Φ v (h : Matrix (Fin n) (Fin n) (v.adicCompletion K)) * Parabolic.matrixCoeff (π v) (ξ v) (ℓ v) h *
    detPow h (s + ((n : ℂ) - 1) / 2)
def finIntegrand (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℂ)
    (π : ∀ v, Representation ℂ (GL (Fin n) (v.adicCompletion K)) (V v)) (ξ : ∀ v, V v)
    (ℓ : ∀ v, Module.Dual ℂ (V v)) (s : ℂ) (y : AdelicGLn.FiniteAdelicGL K n) : ℂ :=
  ∏ᶠ v, localIntegrand Φ π ξ ℓ s v (AdelicGLn.finiteRestrictedEquiv K n y v)
variable {S : Finset (HeightOneSpectrum (𝓞 K))}
  {Φ : ∀ v : HeightOneSpectrum (𝓞 K), Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℂ}
  {π : ∀ v, Representation ℂ (GL (Fin n) (v.adicCompletion K)) (V v)} {ξ : ∀ v, V v}
  {ℓ : ∀ v, Module.Dual ℂ (V v)}
end ZetaNonvanishing₂
section Euler
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
  {V : HeightOneSpectrum (𝓞 K) → Type*} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
  {S : Finset (HeightOneSpectrum (𝓞 K))}
  {Φ : ∀ v : HeightOneSpectrum (𝓞 K), Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℂ}
  {π : ∀ v, Representation ℂ (GL (Fin n) (v.adicCompletion K)) (V v)} {ξ : ∀ v, V v}
  {ℓ : ∀ v, Module.Dual ℂ (V v)}
end Euler
end GJStandardL
end
end GroundTheory.Automorphic


