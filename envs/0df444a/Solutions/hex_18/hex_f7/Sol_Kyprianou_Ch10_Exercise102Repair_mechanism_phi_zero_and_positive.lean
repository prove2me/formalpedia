-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.mechanism_phi_zero_and_positive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T23:47:53.798622+00:00
-- url     : https://prove2.me/submissions/8e0399fd-c2de-436c-9569-a2cb9c916ef1

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_6c.hex_87.Thm_Kyprianou_Ch10_Grey_largest_mechanism_root_exists_and_tail_positive
import Theorems.hex_84.hex_61.Thm_Kyprianou_Ch10_Grey_positive_root_iff_supercritical
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch08 Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDExercises (IsZeroScaleFunction)

theorem solution
    (T : Mechanism.Parameters) (hk : T.killing = 0) (hg : MechanismGrows T)
    (hs : ∃ slope : EReal, HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope)
    (ψ : ℝ → ℝ) (hψ : ∀ θ : ℝ, 0 ≤ θ → ψ θ = Mechanism.psi T (Real.toNNReal θ))
    (hroot : PhiIsLargestRoot ψ 0) :
    Phi ψ 0 = 0 ∧ ∀ θ : ℝ, 0 < θ → 0 < ψ θ := by
  obtain ⟨s,hs,hs0⟩ := hs
  have hNot : ¬ SupercriticalMechanism (Mechanism.psi T) := by
    rintro ⟨u,hu,hu0⟩
    rw [tendsto_nhds_unique hu hs] at hu0
    exact hu0.not_ge hs0
  obtain ⟨r,_,hr,hpos⟩ := Grey.largest_mechanism_root_exists_and_tail_positive T hk hg
  have hr0 : r = 0 := by
    by_contra H
    apply hNot
    apply (Grey.positive_root_iff_supercritical T hk hg).mp
    rw [hr, ENNReal.coe_pos]
    exact pos_iff_ne_zero.mpr H
  have hPos (θ : ℝ) (hθ : 0 < θ) : 0 < ψ θ := by
    rw [hψ θ hθ.le]
    exact hpos _ (by rw [hr0]; exact Real.toNNReal_pos.mpr hθ)
  refine ⟨le_antisymm (le_of_not_gt fun H => (hPos _ H).ne' hroot.2.1.2) hroot.2.1.1,hPos⟩

