-- Prove2me | solution 1 for GroundTheory.Automorphic.GJMatrix.finiteFourierPi_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:08:49.480868+00:00
-- url     : https://prove2.me/submissions/56300c58-0cf2-4b3e-895f-4790c4f26d01

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Theorems.hex_f0.hex_48.Thm_GroundTheory_Automorphic_GJMatrix_finiteTensor_mem
import Theorems.hex_2a.hex_6d.Thm_GroundTheory_Automorphic_GJMatrix_finiteSchwartzBruhatPi_eq_span
import Theorems.hex_70.hex_40.Thm_GroundTheory_Automorphic_GJMatrix_integrable_of_mem_finiteSchwartzBruhatPi
import Theorems.hex_c9.hex_6d.Thm_GroundTheory_Automorphic_GJMatrix_finiteFourierPi_add
import Theorems.hex_12.hex_bc.Thm_GroundTheory_Automorphic_GJMatrix_finiteFourierPi_smul
import Theorems.hex_4b.hex_34.Thm_GroundTheory_Automorphic_GJMatrix_finiteFourierPi_zero
import Theorems.hex_6b.hex_b0.Thm_GroundTheory_Automorphic_GJMatrix_finiteFourierPi_finiteTensor
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
import Theorems.hex_a9.hex_48.Thm_GroundTheory_Global_cosetIndicator_mem_finiteSchwartzBruhat
import Theorems.hex_f0.hex_e9.Thm_GroundTheory_Global_finiteFourier_mem_finiteSchwartzBruhat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField IsDedekindDomain MeasureTheory Measure Filter Topology
open scoped NumberField.AdeleRing nonZeroDivisors Pointwise
noncomputable section
variable (K : Type*) [Field K] [NumberField K] {ι : Type*} [Fintype ι]
variable {K}
namespace GroundTheory.Automorphic.GJMatrix
theorem _root_.solution {f : (ι → 𝔸ᶠ[K]) → ℂ} (hf : f ∈ finiteSchwartzBruhatPi K) :
    finiteFourierPi K f ∈ finiteSchwartzBruhatPi K := by
  rw [finiteSchwartzBruhatPi_eq_span] at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨⟨I, a⟩, rfl⟩ := hg
    rw [finiteFourierPi_finiteTensor]
    exact finiteTensor_mem fun i ↦
      finiteFourier_mem_finiteSchwartzBruhat (cosetIndicator_mem_finiteSchwartzBruhat I (a i))
  | zero => rw [finiteFourierPi_zero]; exact zero_mem _
  | add g h hg hh ihg ihh =>
    rw [← finiteSchwartzBruhatPi_eq_span] at hg hh
    rw [finiteFourierPi_add (integrable_of_mem_finiteSchwartzBruhatPi hg)
      (integrable_of_mem_finiteSchwartzBruhatPi hh)]
    exact add_mem ihg ihh
  | smul c g _ ih =>
    rw [finiteFourierPi_smul]
    exact Submodule.smul_mem _ c ih
end GroundTheory.Automorphic.GJMatrix
