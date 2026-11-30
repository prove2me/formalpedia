-- Prove2me | solution 1 for GlobalTheory.GaugeSubChartSurj.chart_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:06:59.293057+00:00
-- url     : https://prove2.me/submissions/3d038e83-fe99-42c8-957b-49efca44d6fa

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
import Definitions.hex_5a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRiemannianHaarUnitaryJSubgroupOfAlgebra
import Definitions.hex_81.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitarySubgroupChartSurjectiveNearOrigin
import Theorems.hex_34.hex_73.Thm_GlobalTheory_GaugeSubChartSurj_exists_ball_subset
import Theorems.hex_3d.hex_9b.Thm_GlobalTheory_GaugeSubChartSurj_coord_comb
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_CompactDualExists_exp_strict
import Theorems.hex_3d.hex_23.Thm_GlobalTheory_GaugeConst_sqrt_hs
import Theorems.hex_37.hex_7f.Thm_GlobalTheory_UpqExpChart_exists_ball_subset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.GaugeSubChartSurj
variable {n d : ℕ}
open scoped Matrix.Norms.Frobenius
namespace GlobalTheory.GaugeSubChartSurj
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (A : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) (d : ℕ) (E : Fin d → Matrix (Fin n) (Fin n) ℂ), (∀ X ∈ A, ∀ Y ∈ A, X * Y ∈ A) → (∀ i k, ((E i * (E k)ᴴ).trace).re = if i = k then 1 else 0) → (∀ X, (X ∈ A ∧ Formalism.REAL.inG ε X) ↔ X ∈ Submodule.span ℝ (Set.range E)) → ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ < ρ → ∃ g : Formalism.REAL.UJ ε, uMat g - 1 ∈ A ∧ Real.sqrt (Formalism.REAL.hs (uMat g - 1)) < δ ∧ (WithLp.toLp 2 (fun i => (((uMat g - 1) * (E i)ᴴ).trace).re) : EuclideanSpace ℝ (Fin d)) = x := by
  intro n ε A d E hA hE hs δ hδ
  obtain ⟨ρ, hρ, h⟩ := exists_ball_subset (LinearMap.toContinuousLinearMap (comb E))
    (LinearMap.toContinuousLinearMap (coord E)) (coord_comb E hE)
    (f := fun Y => NormedSpace.exp Y - 1)
    (HasStrictFDerivAt.sub_const (f := NormedSpace.exp) 1 CompactDualExists.exp_strict)
    (sub_eq_zero.2 (NormedSpace.exp_zero (𝔸 := Matrix (Fin n) (Fin n) ℂ))) hδ
  refine ⟨ρ, hρ, fun x hx => ?_⟩
  obtain ⟨y, hy, hyx⟩ := h x hx
  have hm : comb E y ∈ A ∧ Formalism.REAL.inG ε (comb E y) :=
    (hs (∑ i, y i • E i)).2 (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  refine ⟨GaugeConst.expJ ε ⟨comb E y, hm.2⟩, GaugeSubExists.exp_sub_one_mem A hA hm.1, ?_, hyx⟩
  rw [GaugeConst.sqrt_hs]
  exact hy
end GlobalTheory.GaugeSubChartSurj
