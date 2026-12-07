-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.tensor_hyps_fourier
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:33:38.67076+00:00
-- url     : https://prove2.me/submissions/9bfc4b9a-17c2-44ad-97d7-82f236830798

import Mathlib
import Definitions.hex_c7.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEngine
import Definitions.hex_16.hex_45.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDual
import Definitions.hex_dc.hex_bc.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLFourier
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Theorems.hex_25.hex_f4.Thm_GroundTheory_Automorphic_GJStandardL_localMatrixFourier_tensor_hyps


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
namespace GroundTheory.Automorphic.GJStandardL
theorem _root_.solution {S : Finset (HeightOneSpectrum (𝓞 K))} (hRS : ramifiedPlaces K ⊆ S)
    {Φ : ∀ v : HeightOneSpectrum (𝓞 K), Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℂ}
    (hS : ∀ v ∈ S, IsSchwartzBruhat (Φ v))
    (h0 : ∀ v ∉ S, Φ v = integralIndicator (v.adicCompletion K) n) :
    (∀ v ∈ S, IsSchwartzBruhat (GJMatrix.localMatrixFourier (GroundTheory.Global.localAdelicChar K v) (Φ v))) ∧
      ∀ v ∉ S, GJMatrix.localMatrixFourier (GroundTheory.Global.localAdelicChar K v) (Φ v) =
        integralIndicator (v.adicCompletion K) n := by
  obtain ⟨h1, h2⟩ := localMatrixFourier_tensor_hyps S Φ hS h0
  refine ⟨fun v hv ↦ h1 v (Finset.mem_union_left _ hv), fun v hv ↦ h2 v ?_⟩
  rw [Finset.mem_union, not_or]
  exact ⟨hv, fun h ↦ hv (hRS h)⟩
end GroundTheory.Automorphic.GJStandardL
