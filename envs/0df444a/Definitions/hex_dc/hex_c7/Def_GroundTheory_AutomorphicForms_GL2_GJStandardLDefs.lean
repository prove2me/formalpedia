-- Prove2me | Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
-- name    : GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T20:19:43.428007+00:00
-- url     : https://prove2.me/theorems/dcc7ab4e-f2df-5bdb-a719-7c6d9a8fbb2a
-- title:
--   GJStandard LDefs
-- statement:
--   Definitions and structural lemmas for GJStandard LDefs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLDefs.lean

import Mathlib
import Definitions.hex_0a.hex_05.Def_GroundTheory_AutomorphicForms_GL2_GJGlobal
import Definitions.hex_02.hex_87.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLUnramified
import Definitions.hex_16.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFEGamma
import Definitions.hex_6a.hex_3d.Def_GroundTheory_AutomorphicForms_GL2_GJFEInduced
import Definitions.hex_cc.hex_d3.Def_GroundTheory_AutomorphicForms_GL2_GJFELevi
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Definitions.hex_e1.hex_6e.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedLevi
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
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
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical
namespace GroundTheory.Automorphic
noncomputable section
namespace GJStandardL
open GodementJacquet GLnLocal
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
instance measurableSpace_infiniteAdelicGL : MeasurableSpace (AdelicGLn.InfiniteAdelicGL K n) := _root_.borel _
instance borelSpace_infiniteAdelicGL : BorelSpace (AdelicGLn.InfiniteAdelicGL K n) := ⟨rfl⟩
variable (K n) in

def archComp : AdelicGLn.AdelicGL K n →* AdelicGLn.InfiniteAdelicGL K n :=
  (MonoidHom.fst _ _).comp (AdelicGLn.prodEquiv K n).toMonoidHom
variable (K n) in

def finComp : AdelicGLn.AdelicGL K n →* AdelicGLn.FiniteAdelicGL K n :=
  (MonoidHom.snd _ _).comp (AdelicGLn.prodEquiv K n).toMonoidHom
variable (n) in

def localComp (v : HeightOneSpectrum (𝓞 K)) :
    AdelicGLn.AdelicGL K n →* GL (Fin n) (v.adicCompletion K) where
  toFun g := AdelicGLn.finiteRestrictedEquiv K n (finComp K n g) v
  map_one' := by rw [map_one, map_one, RestrictedProduct.one_apply]
  map_mul' g h := by rw [map_mul, map_mul, RestrictedProduct.mul_apply]
def archMat (x : Matrix (Fin n) (Fin n) 𝔸[K]) : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K) :=
  x.map Prod.fst
def localMat (v : HeightOneSpectrum (𝓞 K)) (x : Matrix (Fin n) (Fin n) 𝔸[K]) :
    Matrix (Fin n) (Fin n) (v.adicCompletion K) :=
  x.map fun a ↦ a.2 v
def archSchwartz (φ : 𝓢(Fin n × Fin n → mixedEmbedding.mixedSpace K, ℂ))
    (x : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)) : ℂ :=
  φ fun ij ↦ GroundTheory.Global.homeomorphMixedSpace K (x ij.1 ij.2)
def matrixTensor (φ : 𝓢(Fin n × Fin n → mixedEmbedding.mixedSpace K, ℂ))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℂ)
    (x : Matrix (Fin n) (Fin n) 𝔸[K]) : ℂ :=
  archSchwartz φ (archMat x) * ∏ᶠ v, Φ v (localMat v x)
def archAbsDet (x : AdelicGLn.InfiniteAdelicGL K n) : ℝ :=
  ∏ w : InfinitePlace K, ‖((x : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)).det) w‖ ^ w.mult
def archDetPow (x : AdelicGLn.InfiniteAdelicGL K n) (s : ℂ) : ℂ :=
  (archAbsDet x : ℂ) ^ s
def archIntegrand (φ : 𝓢(Fin n × Fin n → mixedEmbedding.mixedSpace K, ℂ))
    (f : AdelicGLn.InfiniteAdelicGL K n → ℂ) (s : ℂ) (x : AdelicGLn.InfiniteAdelicGL K n) : ℂ :=
  archSchwartz φ (x : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)) * f x *
    archDetPow x (s + ((n : ℂ) - 1) / 2)
def archZeta (μ : Measure (AdelicGLn.InfiniteAdelicGL K n))
    (φ : 𝓢(Fin n × Fin n → mixedEmbedding.mixedSpace K, ℂ)) (f : AdelicGLn.InfiniteAdelicGL K n → ℂ)
    (s : ℂ) : ℂ :=
  ∫ x, archIntegrand φ f s x ∂μ
variable (n) in

def integralGLPositiveCompacts (v : HeightOneSpectrum (𝓞 K)) :
    TopologicalSpace.PositiveCompacts (GL (Fin n) (v.adicCompletion K)) where
  carrier := integralGL (v.adicCompletion K) n
  isCompact' := isCompact_integralGL _ n
  interior_nonempty' := by
    rw [(isOpen_integralGL _ n).interior_eq]
    exact ⟨1, (integralGL _ n).one_mem⟩
variable (n) in

def localHaar (v : HeightOneSpectrum (𝓞 K)) : Measure (GL (Fin n) (v.adicCompletion K)) :=
  Measure.haarMeasure (integralGLPositiveCompacts n v)
instance isHaarMeasure_localHaar (v : HeightOneSpectrum (𝓞 K)) : (localHaar n v).IsHaarMeasure := by
  unfold localHaar
  infer_instance
def partialL (S : Finset (HeightOneSpectrum (𝓞 K))) {V : HeightOneSpectrum (𝓞 K) → Type*}
    [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    (π : ∀ v, Representation ℂ (GL (Fin n) (v.adicCompletion K)) (V v)) (s : ℂ) : ℂ :=
  ∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}, LFunction (π v) s
end GJStandardL
end
end GroundTheory.Automorphic


