-- Prove2me | solution 1 for StableMatchingBounds.expected_logOneAddDepths_le_independent
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:13:11.57997+00:00
-- url     : https://prove2.me/submissions/11de1963-1f02-4096-ac43-121f43710edc

import Mathlib
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.UpperLower.Principal
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_b6.hex_61.Def_StableMatchingBounds_GeometricBenchmark_WitnessSeparation
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
import Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
import Definitions.hex_80.hex_bc.Def_StableMatchingBounds_Reveal
import Definitions.hex_e2.hex_37.Def_StableMatchingBounds_Reveal_PriorityMeasure
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_ca.hex_08.Def_StableMatching_Basic_DisjointMarket
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_7f.hex_d7.Def_StableMatching_Basic_LabeledRanks
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_eb.hex_d8.Def_StableMatching_Basic_Submarket
import Definitions.hex_2f.hex_e2.Def_StableMatching_Examples_Basic
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_2c.hex_2e.Def_StableMatching_Lattice_Finite
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_f4.hex_e6.Def_StableMatching_Lattice_PartnerThreshold
import Definitions.hex_75.hex_2a.Def_StableMatching_Rotation_Birkhoff
import Definitions.hex_fe.hex_69.Def_StableMatching_Rotation_ConstructExpose
import Definitions.hex_45.hex_32.Def_StableMatching_Rotation_DefEquality
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_15.hex_f7.Def_StableMatching_Rotation_Elimination_MatchingElimination
import Definitions.hex_de.hex_22.Def_StableMatching_Rotation_Elimination_PartnerConstruction
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
import Definitions.hex_b5.hex_fa.Def_StableMatching_Rotation_Execution
import Definitions.hex_bd.hex_61.Def_StableMatching_Rotation_Exposed
import Definitions.hex_90.hex_2e.Def_StableMatching_Rotation_Order
import Theorems.hex_5f.hex_e1.Thm_StableMatchingBounds_expected_logOneAddDepths_le_resampleWitness

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

namespace StableMatchingBounds

/-- 固定優先度の分布を構成する各座標は確率測度である。 -/
private theorem isProbabilityMeasure_fixedCoordinate
    {n : ℕ} {smp : SMP n} (m : smp.Man) (x : ℝ) (v : smp.Man) :
    IsProbabilityMeasure (if v = m then Measure.dirac x
      else (volume : Measure ℝ).restrict (Set.Icc 0 1)) := by
  split
  · infer_instance
  · constructor
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    simp

/-- 固定優先度の分布では、指定した座標はほとんど確実に固定値を取る。 -/
private theorem ae_eq_revealPriorityWithFixed
    {n : ℕ} {smp : SMP n} (m : smp.Man) (x : ℝ) :
    ∀ᵐ U ∂revealPriorityMeasureWithFixed m x, U m = x := by
  classical
  let ν (w : smp.Man) : Measure ℝ :=
    if w = m then Measure.dirac x else (volume : Measure ℝ).restrict (Set.Icc 0 1)
  letI (w : smp.Man) : IsProbabilityMeasure (ν w) := isProbabilityMeasure_fixedCoordinate m x w
  change ∀ᵐ U ∂Measure.pi ν, U m = x
  have hDirac : ∀ᵐ y ∂ν m, y = x := by
    rw [show ν m = Measure.dirac x by simp [ν], ae_dirac_eq]
    simp
  exact (measurePreserving_eval ν m).quasiMeasurePreserving.ae hDirac

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open StableMatchingBounds


theorem solution
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (m : smp.Man) (x : ℝ) :
    let μ := revealPriorityMeasureWithFixed m x
    μ[fun U => Cone.logOneAddDepths D U U m] ≤
    (μ.prod μ)[fun uv : RevealPriority smp × RevealPriority smp =>
      Cone.logOneAddDepths D uv.1 uv.2 m] := by
  let μ := revealPriorityMeasureWithFixed m x
  let score (S : Finset smp.Man) (uv : RevealPriority smp × RevealPriority smp) :=
    Cone.logOneAddDepths D uv.1 (uv.1.resampleOn S uv.2) m
  have hComparison (S : Finset smp.Man) (hmS : m ∉ S) :
      (∫ uv, score ∅ uv ∂(μ.prod μ)) ≤ (∫ uv, score S uv ∂(μ.prod μ)) := by
    induction S using Finset.induction_on with
    | empty => exact le_rfl
    | insert v S hv ih =>
      have hmS' : m ∉ S := fun hm => hmS (Finset.mem_insert_of_mem hm)
      have hvm : v ≠ m := by
        intro h
        subst v
        exact hmS (Finset.mem_insert_self m S)
      exact (ih hmS').trans (expected_logOneAddDepths_le_resampleWitness D m x S v hv hvm)
  have hStart :
      (∫ uv, score ∅ uv ∂(μ.prod μ)) = ∫ U, Cone.logOneAddDepths D U U m ∂μ := by
    calc
      _ = ∫ uv : RevealPriority smp × RevealPriority smp,
          Cone.logOneAddDepths D uv.1 uv.1 m ∂(μ.prod μ) := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun uv => ?_
        have hEmpty : uv.1.resampleOn ∅ uv.2 = uv.1 := by
          funext v
          simp [RevealPriority.resampleOn]
        simp only [score, hEmpty]
      _ = _ := by
        rw [integral_fun_fst (fun U : RevealPriority smp => Cone.logOneAddDepths D U U m)]
        simp [Measure.real_def]
  let allOther := (Finset.univ : Finset smp.Man).erase m
  have hFinish :
      (∫ uv, score allOther uv ∂(μ.prod μ)) =
        ∫ uv : RevealPriority smp × RevealPriority smp, Cone.logOneAddDepths D uv.1 uv.2 m
          ∂(μ.prod μ) := by
    have hFirst : ∀ᵐ uv ∂μ.prod μ, uv.1 m = x :=
      Measure.quasiMeasurePreserving_fst.ae (ae_eq_revealPriorityWithFixed m x)
    have hSecond : ∀ᵐ uv ∂μ.prod μ, uv.2 m = x :=
      Measure.quasiMeasurePreserving_snd.ae (ae_eq_revealPriorityWithFixed m x)
    apply integral_congr_ae
    filter_upwards [hFirst, hSecond] with uv hU hV
    have hAll : uv.1.resampleOn allOther uv.2 = uv.2 := by
      funext w
      by_cases hw : w = m
      · subst w
        simp [RevealPriority.resampleOn, allOther, hU, hV]
      · simp [RevealPriority.resampleOn, allOther, hw]
    simp only [score, hAll]
  exact hStart.symm.le.trans ((hComparison allOther (Finset.notMem_erase m _)).trans hFinish.le)
