-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_GJStandardL_continuous_localIntegrand__9c6adf58110c
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:31:33.623573+00:00
-- url     : https://prove2.me/submissions/143b9f90-3e74-4746-b170-9db99c42e02d

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump
import Definitions.hex_fd.hex_a4.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEuler
import Theorems.hex_8d.hex_92.Thm_GroundTheory_Automorphic_GJStandardL_continuous_localIntegrand
import Theorems.hex_61.hex_82.Thm_GroundTheory_Automorphic_GodementJacquet_isSchwartzBruhat_integralIndicator
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
variable {S : Finset (HeightOneSpectrum (𝓞 K))}
  {Φ : ∀ v : HeightOneSpectrum (𝓞 K), Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℂ}
  {π : ∀ v, Representation ℂ (GL (Fin n) (v.adicCompletion K)) (V v)} {ξ : ∀ v, V v}
  {ℓ : ∀ v, Module.Dual ℂ (V v)}
theorem solution (hSB : ∀ v ∈ S, IsSchwartzBruhat (Φ v))
    (hS0 : ∀ v ∉ S, Φ v = integralIndicator (v.adicCompletion K) n)
    (hξ : ∀ v, ξ v ∈ smoothVectors (π v)) (s : ℂ) (v : HeightOneSpectrum (𝓞 K)) :
    Continuous (localIntegrand Φ π ξ ℓ s v) := by
  have hΦ : Continuous (Φ v) := by
    by_cases hv : v ∈ S
    · exact (hSB v hv).1.continuous
    · rw [hS0 v hv]
      exact isSchwartzBruhat_integralIndicator.1.continuous
  exact continuous_localIntegrand hΦ (π v) (hξ v) (ℓ v) s
