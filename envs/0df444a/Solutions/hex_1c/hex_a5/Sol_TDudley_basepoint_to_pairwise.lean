-- Prove2me | solution 1 for TDudley.basepoint_to_pairwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:08:03.684834+00:00
-- url     : https://prove2.me/submissions/bdc74b40-9f08-453a-ad48-b0b5ec5f389c

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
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
  {U : Set α} (hU_fin : U.Finite)
  {X : α → ℝ}
  {u₀ : α} (hu₀ : u₀ ∈ U)
  :
  (⨆ u ∈ U, |X u - X u₀|) ≤ ⨆ u ∈ U, ⨆ v ∈ U, |X u - X v| := by
  have : Nonempty α := ⟨u₀⟩
  apply ciSup_le
  intro u
  rw [@ciSup_eq_ite]
  split_ifs with hu
  · exact finite_sup_bound hU_fin X u u₀ hu hu₀
  · exact le_trans (by norm_num) (Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _)
end TDudley
