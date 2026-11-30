-- Prove2me | solution 1 for continuous_picardTerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:44:00.82913+00:00
-- url     : https://prove2.me/submissions/d416efbd-a40d-4c31-a841-29354fe8ebb6

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
theorem _root_.solution {C : ℝ → 𝔸} (hC : Continuous C) (n : ℕ) :
    Continuous (picardTerm C n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have : Continuous fun s => C s * picardTerm C n s := hC.mul ih
    exact intervalIntegral.continuous_primitive (fun a b => this.intervalIntegrable a b) 0
