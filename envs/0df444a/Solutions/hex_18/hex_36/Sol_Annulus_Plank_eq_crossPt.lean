-- Prove2me | solution 1 for Annulus.Plank.eq_crossPt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:33.112027+00:00
-- url     : https://prove2.me/submissions/5fb049d7-d243-4a8c-802d-686b25fae873

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Theorems.hex_e1.hex_99.Thm_Annulus_Plank_ang_ne_zero_iff
public import Theorems.hex_fe.hex_f8.Thm_Annulus_Plank_mem_centerLine
public import Theorems.hex_00.hex_9e.Thm_Annulus_Plank_eq_of_mem_centerLine

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
open Annulus.Plank
namespace Annulus.Plank
theorem _root_.solution {P Q : Plank} (h : P.ang Q ≠ 0) {x : Plane} (hxP : x ∈ P.centerLine)
    (hxQ : x ∈ Q.centerLine) : x = P.crossPt Q := by
  have hs := (P.ang_ne_zero_iff Q).1 h
  have hx := eq_of_mem_centerLine hxP
  have hQ := mem_centerLine.1 hxQ
  rw [hx] at hQ
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real] at hQ
  rw [hx, crossPt]
  congr 2
  field_simp
  linarith
end Annulus.Plank
