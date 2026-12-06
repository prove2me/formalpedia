-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.continuous_archSchwartz
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:19:04.91948+00:00
-- url     : https://prove2.me/submissions/02afe7ef-a14b-4658-8a3e-f5e678b4c170

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump
import Definitions.hex_fd.hex_a4.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEuler
import Theorems.hex_8b.hex_7a.Thm_GroundTheory_Automorphic_GJStandardL_archSchwartz_eq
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
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
  {V : HeightOneSpectrum (𝓞 K) → Type*} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
  {S : Finset (HeightOneSpectrum (𝓞 K))}
  {Φ : ∀ v : HeightOneSpectrum (𝓞 K), Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℂ}
  {π : ∀ v, Representation ℂ (GL (Fin n) (v.adicCompletion K)) (V v)} {ξ : ∀ v, V v}
  {ℓ : ∀ v, Module.Dual ℂ (V v)}
theorem solution (φ : 𝓢(Fin n × Fin n → mixedSpace K, ℂ)) :
    Continuous fun x : AdelicGLn.InfiniteAdelicGL K n ↦
      archSchwartz φ (x : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)) :=
  by
    simp_rw [archSchwartz_eq]
    exact φ.continuous.comp ((archEntries K n).continuous.comp
      (Units.continuous_val : Continuous (Units.val : AdelicGLn.InfiniteAdelicGL K n →
        Matrix (Fin n) (Fin n) (InfiniteAdeleRing K))))
