-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.branching_mechanism_positive_flow_finite_horizon
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:53:37.010972+00:00
-- url     : https://prove2.me/submissions/87b80761-8da4-4cfa-880b-121febe9285c

import Theorems.hex_e8.hex_9d.Thm_Kyprianou_Ch10_LampertiRepair_convex_mechanism_upper_linear_on_compact
import Theorems.hex_31.hex_64.Thm_Kyprianou_Ch10_LampertiRepair_positive_autonomous_ode_on_finite_horizon
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    (T : Mechanism.Parameters)
    (hConvex : ConvexOn ℝ (Ici 0) (fun z : ℝ => Mechanism.psi T z.toNNReal))
    (hGrowth : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Time, -Mechanism.psi T q ≤ C * (1 + (q : ℝ)))
    (q H : ℝ) (hq : 0 < q) (hH : 0 ≤ H) :
    ∃ y : ℝ → ℝ, y 0 = q ∧ ∀ t ∈ Icc 0 H, 0 < y t ∧
      HasDerivWithinAt y (-(Mechanism.psi T (Real.toNNReal (y t)))) (Icc 0 H) t := by
  let ψ := fun z : ℝ => Mechanism.psi T z.toNNReal
  let f := fun z : ℝ => -ψ z
  have h0 : ψ 0 ≤ 0 := by
    simp [ψ,Mechanism.psi,Mechanism.jumpIntegrand]
  obtain ⟨C,hC,hU⟩ := hGrowth
  refine Kyprianou.Ch10.LampertiRepair.positive_autonomous_ode_on_finite_horizon f q H C hq hH hC ?_ ?_ ?_
  · intro z hz
    simpa [f,ψ,Real.coe_toNNReal _ hz] using hU z.toNNReal
  · intro R hR
    obtain ⟨B,hB,h⟩ := Kyprianou.Ch10.LampertiRepair.convex_mechanism_upper_linear_on_compact ψ hConvex h0 R hR
    exact ⟨B,hB,fun z hz => by simpa [f, neg_mul] using neg_le_neg (h z hz)⟩
  · intro l R hl hlR
    have Hsub : Icc l R ⊆ Ioi (0 : ℝ) := fun _ hz => hl.trans_le hz.1
    have hCV : ConvexOn ℝ (Ioi 0) ψ := hConvex.subset Ioi_subset_Ici_self (convex_Ioi _)
    obtain ⟨K,hK⟩ := (hCV.locallyLipschitzOn isOpen_Ioi).mono Hsub
      |>.exists_lipschitzOnWith_of_compact isCompact_Icc
    exact ⟨K,hK.neg⟩
