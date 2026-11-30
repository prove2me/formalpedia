-- Prove2me | solution 1 for WilliamsonShmoys.continuous_path_image_peano_properties__p2m_2a816385_c89c_4f86_af76_d62ca3e4e97f_a1
-- status  : ACCEPTED   (disprove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T11:24:03.949831+00:00
-- url     : https://prove2.me/submissions/a1c67a8d-6bdd-466e-9175-baf293a2054c

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.Compact


set_option autoImplicit false
theorem _root_.solution : ¬ (∀ (γ : ℝ → ℝ × ℝ) (hcont : ContinuousOn γ (Set.Icc 0 1)), IsCompact (Set.range γ) ∧ IsPathConnected (Set.range γ) ∧ LocallyConnectedSpace (Set.range γ)) := by
  intro h
  let γ : ℝ → ℝ × ℝ := fun x => (x, 0)
  have hγ : Continuous γ := continuous_id.prodMk continuous_const
  have hc := (h γ hγ.continuousOn).1
  have hf : Continuous (Prod.fst : ℝ × ℝ → ℝ) := continuous_fst
  obtain ⟨B, hB⟩ := hc.bddAbove_image hf.continuousOn
  have hmem : B + 1 ∈ Prod.fst '' Set.range γ := ⟨γ (B + 1), ⟨B + 1, rfl⟩, rfl⟩
  exact (not_le_of_gt (lt_add_of_pos_right B zero_lt_one)) (hB hmem)

