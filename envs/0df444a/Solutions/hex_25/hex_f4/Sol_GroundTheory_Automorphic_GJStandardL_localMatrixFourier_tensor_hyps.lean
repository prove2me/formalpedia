-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.localMatrixFourier_tensor_hyps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:29:53.154197+00:00
-- url     : https://prove2.me/submissions/b8d02ecc-94d9-4a96-a02c-726782383013

import Mathlib
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Definitions.hex_8c.hex_fb.Def_GroundTheory_AutomorphicForms_RestrictedAddHaarProduct
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_dc.hex_bc.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLFourier
import Theorems.hex_16.hex_23.Thm_GroundTheory_Automorphic_GJStandardL_localMatrixFourier_integralIndicator
import Theorems.hex_61.hex_82.Thm_GroundTheory_Automorphic_GodementJacquet_isSchwartzBruhat_integralIndicator
import Theorems.hex_31.hex_f4.Thm_GroundTheory_Global_continuous_localAdelicChar
import Theorems.hex_2e.hex_d0.Thm_GroundTheory_Global_localAdelicChar_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding Matrix
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal ValuativeRel nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal GJMatrix GroundTheory.Global GroundTheory.LocalField
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJStandardL
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℂ)
    (hS : ∀ v ∈ S, IsSchwartzBruhat (Φ v))
    (h0 : ∀ v ∉ S, Φ v = integralIndicator (v.adicCompletion K) n) :
    (∀ v ∈ S ∪ ramifiedPlaces K, IsSchwartzBruhat (localMatrixFourier (localAdelicChar K v) (Φ v))) ∧
      ∀ v ∉ S ∪ ramifiedPlaces K,
        localMatrixFourier (localAdelicChar K v) (Φ v) = integralIndicator (v.adicCompletion K) n := by
  refine ⟨fun v _ ↦ ?_, fun v hv ↦ ?_⟩
  · have hΦ : IsSchwartzBruhat (Φ v) := by
      by_cases hvS : v ∈ S
      · exact hS v hvS
      · rw [h0 v hvS]
        exact isSchwartzBruhat_integralIndicator
    exact hΦ.localMatrixFourier (continuous_localAdelicChar v) (localAdelicChar_ne_one v)
  · rw [Finset.mem_union, not_or] at hv
    rw [h0 v hv.1, localMatrixFourier_integralIndicator hv.2]
end GroundTheory.Automorphic.GJStandardL
