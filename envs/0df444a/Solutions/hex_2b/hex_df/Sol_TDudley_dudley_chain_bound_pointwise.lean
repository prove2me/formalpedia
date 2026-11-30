-- Prove2me | solution 1 for TDudley.dudley_chain_bound_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:07:48.650786+00:00
-- url     : https://prove2.me/submissions/ae5806cd-bb00-437c-a7f2-0f0d176af315

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_77.hex_53.Thm_TDudley_chain_projection_mem
import Theorems.hex_e6.hex_ad.Thm_TDudley_chain_projection_bound
import Theorems.hex_9a.hex_84.Thm_TDudley_finite_sup_bound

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
  {α : Type*}
  {X : α → ℝ}
  {L : ℕ} (hL : 1 ≤ L)
  {U_seq : ℕ → Set α}
  {pi_map : ℕ → α → α}
  (hU_finite : ∀ m, (U_seq m).Finite)
  (h_chain : ∀ m < L, ∀ u ∈ U_seq (m + 1), pi_map m u ∈ U_seq m)
  (u : α) (hu : u ∈ U_seq L)
  (v : α) (hv : v ∈ U_seq L)
  :
  |X u - X v| ≤
  (⨆ x ∈ U_seq 1, ⨆ y ∈ U_seq 1, |X x - X y|) +
  2 * ∑ k ∈ Finset.range (L - 1), (⨆ z ∈ U_seq (k + 2), |X z - X (pi_map (k + 1) z)|) := by
    
    set u1 := chain_projection L pi_map u 1
    set v1 := chain_projection L pi_map v 1
    have h_triangle : |X u - X v| ≤ |X u - X u1| + |X u1 - X v1| + |X v1 - X v| := by
      cases abs_cases ( X u - X v ) <;> cases abs_cases ( X u - X u1 ) <;> cases abs_cases ( X u1 - X v1 ) <;> cases abs_cases ( X v1 - X v ) <;> linarith;
    have h_chain_bound : ∀ (w : α) (hw : w ∈ U_seq L), |X w - X (chain_projection L pi_map w 1)| ≤ ∑ k ∈ Finset.range (L - 1), (⨆ z ∈ U_seq (k + 2), |X z - X (pi_map (k + 1) z)|) := by
      exact fun w hw => chain_projection_bound hL hU_finite w hw h_chain;
    
    have h_sup_bound : |X u1 - X v1| ≤ ⨆ x ∈ U_seq 1, ⨆ y ∈ U_seq 1, |X x - X y| := by
      apply_rules [ finite_sup_bound ];
      · apply_rules [ chain_projection_mem ];
      · exact chain_projection_mem L pi_map v hv h_chain 1 ( by linarith );
    linarith [ h_chain_bound u hu, h_chain_bound v hv, abs_sub_comm ( X v1 ) ( X v ) ]
end TDudley
