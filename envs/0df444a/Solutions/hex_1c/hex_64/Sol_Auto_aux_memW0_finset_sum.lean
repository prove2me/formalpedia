-- Prove2me | solution 1 for Auto.aux_memW0_finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:21:04.117762+00:00
-- url     : https://prove2.me/submissions/58eefade-d8e2-4887-b5a8-90bd64fa7fa0

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_81.hex_aa.Thm_Auto_aux_memW0_add

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {E ι : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasureSpace E] [BorelSpace E] (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, MemW0 (f i)) :
    MemW0 (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨continuous_zero, ?_⟩
      change Integrable (wienerEnvelope (fun _ : E => (0 : ℝ)) 1)
      have hzeroEnv : wienerEnvelope (fun _ : E => (0 : ℝ)) 1 = 0 := by
        funext x
        simp [wienerEnvelope]
      rw [hzeroEnv]
      exact integrable_zero E ℝ (volume : Measure E)
  | insert a s ha hs =>
      have hrest : MemW0 (fun x => ∑ i ∈ s, f i x) := by
        apply hs
        intro i hi
        exact hf i (Finset.mem_insert_of_mem hi)
      have hadd := aux_memW0_add (hf a (Finset.mem_insert_self _ _)) hrest
      convert hadd using 1
      funext x
      rw [Finset.sum_insert ha]
end Auto
