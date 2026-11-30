-- Prove2me | solution 1 for TDudley.sub_gaussian_max_abs_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:07:00.48088+00:00
-- url     : https://prove2.me/submissions/b31be45f-d361-4a46-b4b1-5da0939bb40a

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_74.hex_05.Thm_TDudley_metric_entropy_bound_for_sub_gaussian_maxima
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm


set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley
namespace TDudley
theorem _root_.solution
  {Ω : Type*} [MeasurableSpace Ω]
  {ι : Type*} [Fintype ι] [Nonempty ι]
  {Y : ι → Ω → ℝ} {σ_sq : ℝ} (hσ : 0 ≤ σ_sq)
  {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  (h_sg : ∀ i, IsSubGaussian (Y i) σ_sq μ) :
  ∫ ω, (⨆ i, |Y i ω|) ∂μ ≤ Real.sqrt (2 * σ_sq * Real.log (2 * Fintype.card ι)) := by
    
    set Z : (ι ⊕ ι) → Ω → ℝ := fun i ω => Sum.elim (fun i => Y i ω) (fun i => -Y i ω) i;
    have hZ_subgaussian : ∀ i, IsSubGaussian (Z i) σ_sq μ := by
      intro i
      rcases i with i | i
      · exact h_sg i
      · rcases h_sg i with ⟨hσi, hYi⟩
        exact ⟨hσi, by
          change HasSubgaussianMGF (-Y i) ⟨σ_sq, hσi⟩ μ
          exact hYi.neg⟩
    
    have h_metric_entropy_bound : ∫ ω, ⨆ i, Z i ω ∂μ ≤ Real.sqrt (2 * σ_sq * Real.log (Fintype.card (ι ⊕ ι))) := by
      convert metric_entropy_bound_for_sub_gaussian_maxima _ _ _;
      any_goals assumption;
      any_goals exact fun i ω => Z ( Fintype.equivFin ( ι ⊕ ι ) |>.symm i ) ω;
      · rw [ ← Equiv.iSup_comp ( Fintype.equivFin ( ι ⊕ ι ) |> Equiv.symm ) ];
      · exact Fintype.card_pos_iff.mpr ⟨ Sum.inl ( Classical.arbitrary ι ) ⟩;
      · exact fun k => hZ_subgaussian _;
    convert h_metric_entropy_bound using 3 <;> norm_num [ two_mul ];
    rw [ @ciSup_eq_of_forall_le_of_forall_lt_exists_gt ];
    · intro i; exact (by
      exact max_le ( le_ciSup ( Finite.bddAbove_range fun i => Z i _ ) ( Sum.inl i ) ) ( le_ciSup ( Finite.bddAbove_range fun i => Z i _ ) ( Sum.inr i ) ));
    · intro w hw;
      contrapose! hw;
      convert ciSup_le _;
      · exact Sum.nonemptyRight;
      · rintro ( i | i ) <;> [ exact le_trans ( le_abs_self _ ) ( hw i ) ; exact le_trans ( neg_le_abs _ ) ( hw i ) ]
end TDudley
