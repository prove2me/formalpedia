-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.non_supercritical_mechanism_zero_or_grows
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:08:27.531742+00:00
-- url     : https://prove2.me/submissions/f26d3c2a-fe37-41a3-a55d-c603b187e37b

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Theorems.hex_5f.hex_5e.Thm_Kyprianou_Ch10_Grey_supercritical_iff_negative_mechanism_value
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.Grey

theorem solution (T : Mechanism.Parameters) (hk : T.killing = 0)
    (hn : ¬ SupercriticalMechanism (Mechanism.psi T)) :
    (∀ θ : Time, Mechanism.psi T θ = 0) ∨ MechanismGrows T := by
  by_cases f : ∀ θ : Time, Mechanism.psi T θ = 0
  · exact Or.inl f
  right
  obtain ⟨a,ha⟩ := not_forall.mp f
  have hψ0 : Mechanism.psi T 0 = 0 := by simp [Mechanism.psi, Mechanism.jumpIntegrand,hk]
  have ha' : 0 < a := by
    by_contra! H
    exact ha (by rwa [le_antisymm H zero_le])
  have hpa : 0 < Mechanism.psi T a := by
    by_contra! H
    apply hn
    exact (supercritical_iff_negative_mechanism_value T hk).mpr
      ⟨a,ha',lt_of_le_of_ne H ha⟩
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha'
  let c := Mechanism.psi T a / (a : ℝ)
  have hc : 0 < c := div_pos hpa haR
  have hcv := (branching_psi_continuous_convex T).2.2
  unfold MechanismGrows
  refine tendsto_atTop.2 (fun B => ?_)
  let A : Time := Real.toNNReal (max ((a : ℝ) + 1) (B / c))
  have hA : (A : ℝ) = max ((a : ℝ) + 1) (B / c) :=
    Real.coe_toNNReal _ ((by positivity : 0 ≤ (a : ℝ) + 1).trans (le_max_left _ _))
  filter_upwards [eventually_ge_atTop A] with b hb
  have hbr : (A : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  rw [hA] at hbr
  have hab : (a : ℝ) < (b : ℝ) := by linarith [(le_max_left ((a : ℝ) + 1) (B / c)).trans hbr]
  have hs := hcv.secant_mono_aux2 (x := (0 : ℝ)) (y := (a : ℝ)) (z := (b : ℝ))
    (by simp) b.coe_nonneg haR hab
  simp only [Real.toNNReal_coe,Real.toNNReal_zero,hψ0,sub_zero] at hs
  have hb0 : 0 < (b : ℝ) := haR.trans hab
  have hbB : B / c ≤ (b : ℝ) := (le_max_right _ _).trans hbr
  exact ((div_le_iff₀ hc).mp hbB).trans
    (by rw [mul_comm]; exact (le_div_iff₀ hb0).mp hs)
