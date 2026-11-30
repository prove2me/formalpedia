-- Prove2me | solution 1 for Kyprianou.Ch05.exercise52ArrivalMarkSequenceIndepV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-26T18:53:41.9168+00:00
-- url     : https://prove2.me/submissions/5a320116-dee9-402a-b090-7c1ccab637bb

import Mathlib
import Theorems.hex_66.hex_6d.Thm_levy_foundations_iIndepFun_setRestrict_pairwiseDisjoint
import Definitions.hex_74.hex_7d.Def_levy_foundations_jumpCount
import Definitions.hex_6e.hex_44.Def_levy_foundations_arrival
import Definitions.hex_6a.hex_1c.Def_LeanLevy_Processes_CompoundPoisson
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_b8.hex_7a.Def_levy_foundations_isCompoundPoissonDriver
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Set
open Kyprianou.Ch05
/-- Group independent coordinates into the two disjoint sequence blocks. -/
theorem solution
    {Lambda : Type} [MeasurableSpace Lambda] (Q : Measure Lambda)
    [IsProbabilityMeasure Q] (arrival marks : ℕ → Lambda → ℝ)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (hd : LevyFoundations.IsCompoundPoissonDriver arrival marks 1 F Q) :
    IndepFun (fun w n => arrival n w) (fun w n => marks n w) Q := by
  let blk : Bool → Set (ℕ ⊕ ℕ) := fun b =>
    if b then Set.range Sum.inl else Set.range Sum.inr
  have hall : ∀ i : ℕ ⊕ ℕ, Measurable (Sum.elim arrival marks i) :=
    Sum.rec hd.measurable_interarrival hd.measurable_mark
  have hS : Pairwise (Function.onFun Disjoint blk) := by
    intro i j hij
    cases i <;> cases j <;> simp_all [blk, Function.onFun, Set.disjoint_left]
  have hgroup := levy_foundations_iIndepFun_setRestrict_pairwiseDisjoint hall hd.indep hS
  have hTT := hgroup.indepFun (by decide : true ≠ false)
  have hGτm : Measurable (fun (x : ↥(blk true) → ℝ) (i : ℕ) =>
      x ⟨Sum.inl i, (show Sum.inl i ∈ blk true from ⟨i,rfl⟩)⟩) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hGYm : Measurable (fun (x : ↥(blk false) → ℝ) (i : ℕ) =>
      x ⟨Sum.inr i, (show Sum.inr i ∈ blk false from ⟨i,rfl⟩)⟩) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  exact hTT.comp hGτm hGYm
