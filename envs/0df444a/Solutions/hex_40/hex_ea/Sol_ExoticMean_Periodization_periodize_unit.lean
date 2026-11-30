-- Prove2me | solution 1 for ExoticMean.Periodization.periodize_unit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:58.698215+00:00
-- url     : https://prove2.me/submissions/cc1843ba-06f6-4ff9-b6bf-ff4340c74f9f

module
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Theorems.hex_6a.hex_59.Thm_ExoticMean_Periodization_TestFunction_periodize_ae
public import Theorems.hex_c4.hex_46.Thm_ExoticMean_one_ae


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
open ExoticMean ExoticMean.Periodization
namespace ExoticMean.Periodization
theorem _root_.solution : periodize (interval 0 1 1) = one := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [(interval 0 1 1).periodize_ae, one_ae] with r hr h1
  rw [hr, h1]
  obtain ⟨k, hk, huniq⟩ := existsUnique_add_zsmul_mem_Ioc (by norm_num : (0 : ℝ) < 1) r 0
  have hk' : r + (k : ℝ) ∈ Ioc (0 : ℝ) 1 := by simpa using hk
  unfold raw
  rw [tsum_eq_single k]
  · change (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (r + k) = 1
    exact indicator_of_mem hk' _
  · intro j hj
    change (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (r + j) = 0
    apply indicator_of_notMem
    intro hjmem
    apply hj
    apply huniq
    simpa using hjmem
end ExoticMean.Periodization
