-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.det_mem_units_of_mem_integralGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:43:52.933902+00:00
-- url     : https://prove2.me/submissions/0bda4387-3dfb-4a9f-a844-c8e13630d8e0

import Mathlib
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Theorems.hex_bf.hex_82.Thm_GroundTheory_Global_mem_valuationInteger_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Matrix Filter
  Topology
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution {v : HeightOneSpectrum (𝓞 K)}
    {k : GL (Fin 2) (v.adicCompletion K)} (hk : k ∈ GLnLocal.integralGL (v.adicCompletion K) 2) :
    Matrix.GeneralLinearGroup.det k ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units := by
  obtain ⟨h1, h2⟩ := (GLnLocal.mem_integralGL_iff _ _).1 hk
  have h1' : ∀ i j, (k : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) i j ∈
      v.adicCompletionIntegers K := fun i j ↦ (mem_valuationInteger_iff v _).1 (h1 i j)
  have h2' : ∀ i j, ((k⁻¹ : GL (Fin 2) (v.adicCompletion K)) : Matrix (Fin 2) (Fin 2) _) i j ∈
      v.adicCompletionIntegers K := fun i j ↦ (mem_valuationInteger_iff v _).1 (h2 i j)
  rw [Submonoid.mem_units_iff]
  refine ⟨?_, ?_⟩
  · change ((Matrix.GeneralLinearGroup.det k : (v.adicCompletion K)ˣ) : v.adicCompletion K) ∈
      v.adicCompletionIntegers K
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    exact sub_mem (mul_mem (h1' 0 0) (h1' 1 1)) (mul_mem (h1' 0 1) (h1' 1 0))
  · change (((Matrix.GeneralLinearGroup.det k)⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) ∈
      v.adicCompletionIntegers K
    rw [← map_inv, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    exact sub_mem (mul_mem (h2' 0 0) (h2' 1 1)) (mul_mem (h2' 0 1) (h2' 1 0))
end GroundTheory.Automorphic.GodementSection
