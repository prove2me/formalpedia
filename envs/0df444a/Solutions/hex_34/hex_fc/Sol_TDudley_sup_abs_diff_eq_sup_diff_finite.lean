-- Prove2me | solution 1 for TDudley.sup_abs_diff_eq_sup_diff_finite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:07:43.743532+00:00
-- url     : https://prove2.me/submissions/6847e274-1437-4c61-9f7f-10407078386a

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_9a.hex_84.Thm_TDudley_finite_sup_bound
import Theorems.hex_f5.hex_94.Thm_TDudley_sSup_abs_eq_sSup_of_symmetric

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
theorem _root_.solution {α : Type*} {f : α → ℝ} (S : Set α) (hS : S.Finite) (hS_nonempty : S.Nonempty) :
  (⨆ u ∈ S, ⨆ v ∈ S, |f u - f v|) = (⨆ u ∈ S, ⨆ v ∈ S, f u - f v) := by
    
    set D := {d : ℝ | ∃ u ∈ S, ∃ v ∈ S, d = f u - f v} with hD;
    
    have hD_bounded : BddAbove D ∧ BddBelow D := by
      exact ⟨ ⟨ ∑ u ∈ hS.toFinset, |f u| + ∑ u ∈ hS.toFinset, |f u|, by rintro x ⟨ u, hu, v, hv, rfl ⟩ ; cases abs_cases ( f u ) <;> cases abs_cases ( f v ) <;> linarith [ Finset.single_le_sum ( fun a _ => abs_nonneg ( f a ) ) ( hS.mem_toFinset.mpr hu ), Finset.single_le_sum ( fun a _ => abs_nonneg ( f a ) ) ( hS.mem_toFinset.mpr hv ) ] ⟩, ⟨ - ( ∑ u ∈ hS.toFinset, |f u| + ∑ u ∈ hS.toFinset, |f u| ), by rintro x ⟨ u, hu, v, hv, rfl ⟩ ; cases abs_cases ( f u ) <;> cases abs_cases ( f v ) <;> linarith [ Finset.single_le_sum ( fun a _ => abs_nonneg ( f a ) ) ( hS.mem_toFinset.mpr hu ), Finset.single_le_sum ( fun a _ => abs_nonneg ( f a ) ) ( hS.mem_toFinset.mpr hv ) ] ⟩ ⟩;
    
    have hD_abs_eq_D : sSup (Set.image abs D) = sSup D := by
      apply_rules [ sSup_abs_eq_sSup_of_symmetric ];
      · exact ⟨ _, ⟨ hS_nonempty.some, hS_nonempty.choose_spec, hS_nonempty.some, hS_nonempty.choose_spec, rfl ⟩ ⟩;
      · exact hD_bounded.1;
      · rintro _ ⟨ u, hu, v, hv, rfl ⟩ ; exact ⟨ v, hv, u, hu, by ring ⟩;
    convert hD_abs_eq_D using 1;
    · rw [ @csSup_eq_of_forall_le_of_forall_lt_exists_gt ];
      · exact ⟨ _, ⟨ _, ⟨ hS_nonempty.some, hS_nonempty.choose_spec, hS_nonempty.some, hS_nonempty.choose_spec, rfl ⟩, rfl ⟩ ⟩;
      · simp +zetaDelta at *;
        intro a x u hu v hv; subst hv; exact finite_sup_bound hS f x u hu v;
      · intro w hw;
        contrapose! hw;
        convert ciSup_le _;
        · exact ⟨ hS_nonempty.some ⟩;
        · intro x;
          rw [ @ciSup_eq_ite ];
          split_ifs with hx;
          · convert ciSup_le _;
            · exact ⟨ x ⟩;
            · intro y; rw [ @ciSup_eq_ite ] ; split_ifs with h;
              · exact hw _ ⟨_, ⟨x, hx, y, h, rfl⟩, rfl⟩;
              · simp only [Real.sSup_empty]; exact le_trans (abs_nonneg _) (hw _ ⟨_, ⟨hS_nonempty.some, hS_nonempty.choose_spec, hS_nonempty.some, hS_nonempty.choose_spec, rfl⟩, rfl⟩);
          · simp +decide [ Real.sSup_empty ];
            exact le_trans ( abs_nonneg _ ) ( hw _ ⟨ _, ⟨ hS_nonempty.some, hS_nonempty.choose_spec, hS_nonempty.some, hS_nonempty.choose_spec, rfl ⟩, rfl ⟩ );
    · convert ( ciSup_eq_of_forall_le_of_forall_lt_exists_gt _ _ );
      · exact ⟨ hS_nonempty.some ⟩;
      · intro u; by_cases hu : u ∈ S <;> simp +decide [ hu ] ;
        · convert ciSup_le fun v => ?_;
          · exact ⟨ u ⟩;
          · rw [ @ciSup_eq_ite ];
            split_ifs <;> [ exact le_csSup hD_bounded.1 ⟨ u, hu, v, ‹_›, rfl ⟩ ; exact le_trans ( by norm_num ) ( show 0 ≤ sSup D from le_trans ( by norm_num ) ( le_csSup hD_bounded.1 ⟨ u, hu, u, hu, rfl ⟩ ) ) ];
        · exact le_trans ( by norm_num ) ( le_csSup hD_bounded.1 ⟨ hS_nonempty.some, hS_nonempty.choose_spec, hS_nonempty.some, hS_nonempty.choose_spec, rfl ⟩ );
      · intro w hw;
        rcases exists_lt_of_lt_csSup ( show D.Nonempty from ⟨ _, ⟨ hS_nonempty.some, hS_nonempty.choose_spec, hS_nonempty.some, hS_nonempty.choose_spec, rfl ⟩ ⟩ ) hw with ⟨ d, ⟨ u, hu, v, hv, rfl ⟩, hd ⟩;
        use u;
        simp +decide [ hu ];
        refine' lt_of_lt_of_le hd ( le_trans _ ( le_ciSup _ v ) );
        · exact le_ciSup ⟨f u - f v, Set.forall_mem_range.2 fun _ => le_rfl⟩ hv;
        · refine' ⟨ ∑ x ∈ hS.toFinset, |f u - f x|, Set.forall_mem_range.2 fun x => _ ⟩;
          rw [ @ciSup_eq_ite ];
          split_ifs <;> [ exact le_trans ( le_abs_self _ ) ( Finset.single_le_sum ( fun x _ => abs_nonneg ( f u - f x ) ) ( hS.mem_toFinset.mpr ‹_› ) ) ; exact le_trans ( by norm_num ) ( Finset.sum_nonneg fun x _ => abs_nonneg _ ) ]
end TDudley
