-- Prove2me | solution 1 for Auto.aux_memW0_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:13:07.445483+00:00
-- url     : https://prove2.me/submissions/ac4a441d-aba9-4ec0-8f85-14f78ff74017

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_c5.hex_74.Thm_Auto_MemW0_aux_continuous
public import Theorems.hex_49.hex_14.Thm_Auto_MemW0_aux_integrable_envelope


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasureSpace E] [BorelSpace E] {f : E → ℝ} (hf : MemW0 f) :
    MemW0 (fun x => -f x) := by
  refine ⟨hf.aux_continuous.neg, ?_⟩
  have hEnvelope : wienerEnvelope (fun x : E => -f x) 1 = wienerEnvelope f 1 := by
    funext x
    simp [wienerEnvelope]
  rw [hEnvelope]
  exact hf.aux_integrable_envelope
end Auto
