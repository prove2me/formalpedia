-- Prove2me | solution 1 for Auto.aux_integralFct_scale_band_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:49:22.254135+00:00
-- url     : https://prove2.me/submissions/5849c36f-c985-4527-b74c-777a82635203

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u
namespace Auto
theorem _root_.solution (s t x : ℝ) (hs : 0 < s)
    (ht : t ∈ Set.Icc 1 2)
    (h : s * t * x ∈ Set.Icc (-1 : ℝ) (-(1 / 4 : ℝ)) ∪ Set.Icc (1 / 4 : ℝ) 1) :
    x ∈ Set.Icc (-s⁻¹) (-(1 / 8 : ℝ) * s⁻¹) ∪
      Set.Icc ((1 / 8 : ℝ) * s⁻¹) s⁻¹ := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
  have hp : 0 < s * t := mul_pos hs htpos
  rcases h with hneg | hpos
  · left
    constructor
    · apply le_of_mul_le_mul_left _ hp
      calc
        (s * t) * (-s⁻¹) = -t := by field_simp [hs.ne']
        _ ≤ -1 := by linarith [ht.1]
        _ ≤ s * t * x := hneg.1
    · apply le_of_mul_le_mul_left _ hp
      calc
        s * t * x ≤ -(1 / 4 : ℝ) := hneg.2
        _ ≤ (s * t) * (-(1 / 8 : ℝ) * s⁻¹) := by
          have heq : (s * t) * (-(1 / 8 : ℝ) * s⁻¹) = -t / 8 := by
            field_simp [hs.ne']
          rw [heq]
          linarith [ht.2]
  · right
    constructor
    · apply le_of_mul_le_mul_left _ hp
      calc
        (s * t) * ((1 / 8 : ℝ) * s⁻¹) = t / 8 := by
          field_simp [hs.ne']
        _ ≤ 1 / 4 := by linarith [ht.2]
        _ ≤ s * t * x := hpos.1
    · apply le_of_mul_le_mul_left _ hp
      calc
        s * t * x ≤ 1 := hpos.2
        _ ≤ t := by linarith [ht.1]
        _ = (s * t) * s⁻¹ := by field_simp [hs.ne']
end Auto
