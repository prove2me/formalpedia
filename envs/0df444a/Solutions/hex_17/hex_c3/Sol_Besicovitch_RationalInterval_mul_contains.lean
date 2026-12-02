-- Prove2me | solution 1 for Besicovitch.RationalInterval.mul_contains
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:13:51.998883+00:00
-- url     : https://prove2.me/submissions/b159807d-5c5b-4fbc-834c-e86540bc334f

module
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Definitions.hex_29.hex_43.Def_Besicovitch_Certificates_RationalInterval
section
@[expose] public section
open Set
namespace Besicovitch
namespace RationalInterval
private theorem mul_mem_Icc {a b c d x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc c d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hLac : min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ a * c :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hLad : min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ a * d :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hLbc : min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ b * c :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hLbd : min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ b * d :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hUac : a * c ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hUad : a * d ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hUbc : b * c ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hUbd : b * d ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  constructor
  · by_cases hy0 : 0 ≤ y
    · have haxy : a * y ≤ x * y := mul_le_mul_of_nonneg_right hx.1 hy0
      by_cases ha0 : 0 ≤ a
      · exact hLac.trans <| (mul_le_mul_of_nonneg_left hy.1 ha0).trans haxy
      · exact hLad.trans <| (mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge ha0)).trans haxy
    · have hbxy : b * y ≤ x * y := mul_le_mul_of_nonpos_right hx.2 (le_of_not_ge hy0)
      by_cases hb0 : 0 ≤ b
      · exact hLbc.trans <| (mul_le_mul_of_nonneg_left hy.1 hb0).trans hbxy
      · exact hLbd.trans <| (mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge hb0)).trans hbxy
  · by_cases hy0 : 0 ≤ y
    · have hxyb : x * y ≤ b * y := mul_le_mul_of_nonneg_right hx.2 hy0
      by_cases hb0 : 0 ≤ b
      · exact hxyb.trans <| (mul_le_mul_of_nonneg_left hy.2 hb0).trans hUbd
      · exact hxyb.trans <| (mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge hb0)).trans hUbc
    · have hxya : x * y ≤ a * y := mul_le_mul_of_nonpos_right hx.1 (le_of_not_ge hy0)
      by_cases ha0 : 0 ≤ a
      · exact hxya.trans <| (mul_le_mul_of_nonneg_left hy.2 ha0).trans hUad
      · exact hxya.trans <| (mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge ha0)).trans hUac
end RationalInterval
namespace RationalExpression
end RationalExpression
end Besicovitch
end
end

set_option autoImplicit false
@[expose] public section
public section
open Set
open Besicovitch
open Besicovitch.RationalInterval
namespace Besicovitch.RationalInterval
theorem _root_.solution {I J : RationalInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (I.mul J).Contains (x * y) := by
  simpa only [Contains, mul, Rat.cast_min, Rat.cast_max, Rat.cast_mul] using
    mul_mem_Icc hx hy
end Besicovitch.RationalInterval
