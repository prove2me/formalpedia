-- Prove2me | solution 1 for StableMatchingBounds.measure_maxUnrevealedDepth_ge_withFixed
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:14:07.496539+00:00
-- url     : https://prove2.me/submissions/b0265a5f-f17a-4662-8072-f2d9123a52a4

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
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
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
import Theorems.hex_5e.hex_2e.Thm_StableMatchingBounds_Cone_isUnrevealedAtDepth_iff_le_maxUnrevealedDepth

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped BigOperators

namespace StableMatchingBounds

/-- 任意の男性の優先度は単位区間上の一様分布に従う。 -/
private theorem measurePreserving_revealPriority_eval {n : ℕ} (smp : SMP n) (m : smp.Man) :
    MeasurePreserving (fun U : RevealPriority smp => U m)
      (revealPriorityMeasure smp) ((volume : Measure ℝ).restrict (Set.Icc 0 1)) := by
  letI := unitInterval_isProbabilityMeasure
  exact measurePreserving_eval (fun _ : smp.Man => (volume : Measure ℝ).restrict (Set.Icc 0 1)) m

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory

open scoped ENNReal

namespace StableMatchingBounds

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory

open scoped ENNReal

open StableMatchingBounds


theorem solution
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) (hk : 0 < k) :
    let p := ENNReal.ofReal (1 - x)
    let q := revealPriorityMeasureWithFixed m x
      {U | k ≤ Cone.maxUnrevealedDepth D dir U m}
    q = (match Cone.kthSupport D dir m k with
      | none => 0
      | some S => p ^ (S \ {m}).ncard) ∧ q ≤ p ^ k := by
  classical
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  let depth := j + 1
  let p := ENNReal.ofReal (1 - x)
  let tail : Set (RevealPriority smp) := {U | depth ≤ Cone.maxUnrevealedDepth D dir U m}
  change revealPriorityMeasureWithFixed m x tail =
    (match Cone.kthSupport D dir m depth with
    | none => 0
    | some S => p ^ (S \ {m}).ncard) ∧
    revealPriorityMeasureWithFixed m x tail ≤ p ^ depth
  cases hS : Cone.kthSupport D dir m depth with
  | none =>
    have hEmpty : tail = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro U hU
      obtain ⟨S, hS', _⟩ :=
        (Cone.isUnrevealedAtDepth_iff_le_maxUnrevealedDepth D dir U m depth).mpr hU
      rw [hS] at hS'
      cases hS'
    simp [hEmpty]
  | some S =>
    let witnesses := S \ {m}
    let unitInterval := (volume : Measure ℝ).restrict (Set.Icc 0 1)
    let coordinate (v : smp.Man) : Measure ℝ :=
      if v = m then Measure.dirac x else unitInterval
    have hUnitInterval : IsProbabilityMeasure unitInterval := by
      constructor
      change (volume.restrict (Set.Icc 0 1)) Set.univ = 1
      rw [← (measurePreserving_revealPriority_eval smp m).map_eq,
        Measure.map_apply (measurable_pi_apply m) MeasurableSet.univ]
      simp
    letI (v : smp.Man) : IsProbabilityMeasure (coordinate v) := by
      unfold coordinate
      split
      · infer_instance
      · exact hUnitInterval
    have hm : ∀ᵐ U ∂Measure.pi coordinate, U m = x := by
      have hEval := measurePreserving_eval coordinate m
      have hDirac : ∀ᵐ y ∂coordinate m, y = x := by
        rw [show coordinate m = Measure.dirac x by simp [coordinate], ae_dirac_eq]
        simp
      exact hEval.quasiMeasurePreserving.ae hDirac

    -- 唯一の条件は、各証人の座標が x を超えることである。
    let box (v : smp.Man) : Set ℝ := if v ∈ witnesses then Set.Ioi x else Set.univ
    have hTail : tail =ᶠ[ae (Measure.pi coordinate)] Set.univ.pi box := by
      filter_upwards [hm] with U hUm
      apply propext
      change depth ≤ Cone.maxUnrevealedDepth D dir U m ↔ U ∈ Set.univ.pi box
      rw [← Cone.isUnrevealedAtDepth_iff_le_maxUnrevealedDepth, Set.mem_univ_pi]
      constructor
      · rintro ⟨T, hT, hLater⟩ v
        rw [hS] at hT
        cases hT
        by_cases hv : v ∈ witnesses
        · have hBefore := hLater v hv
          change U m < U v at hBefore
          simpa [box, hv, hUm] using hBefore
        · simp [box, hv]
      · intro hBox
        refine ⟨S, hS, ?_⟩
        intro v hv
        have h := hBox v
        change U m < U v
        simpa [box, (show v ∈ witnesses from hv), hUm] using h

    have hSingle : unitInterval (Set.Ioi x) = p := by
      have hIntersect : Set.Ioi x ∩ Set.Icc 0 1 = Set.Ioc x 1 := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hx.1.le.trans h.1.le, h.2⟩⟩
      change (volume.restrict (Set.Icc 0 1)) (Set.Ioi x) = p
      rw [Measure.restrict_apply measurableSet_Ioi, hIntersect, Real.volume_Ioc]
    have hFactor (v : smp.Man) : coordinate v (box v) = if v ∈ witnesses then p else 1 := by
      by_cases hv : v ∈ witnesses
      · have hNe : v ≠ m := fun hEq => hv.2 (Set.mem_singleton_iff.mpr hEq)
        simp [coordinate, box, hv, hNe, hSingle]
      · simp [box, hv]
    have hMeasure : revealPriorityMeasureWithFixed m x tail = p ^ witnesses.ncard := by
      change Measure.pi coordinate tail = _
      rw [measure_congr hTail, Measure.pi_pi]
      simp_rw [hFactor]
      rw [← Finset.prod_filter, Finset.prod_const]
      have hFilter : (Finset.univ.filter fun v : smp.Man => v ∈ witnesses) =
          (Set.toFinite witnesses).toFinset := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset]
      rw [hFilter, ← Set.ncard_eq_toFinset_card]

    have hSize := Cone.succ_le_kthSupportSize D dir m depth
    rw [Cone.kthSupportSize, hS] at hSize
    change ((depth + 1 : ℕ) : ℕ∞) ≤ S.encard at hSize
    rw [← (Set.toFinite S).cast_ncard_eq] at hSize
    have hSizeNat : depth + 1 ≤ S.ncard := by exact_mod_cast hSize
    have hWitnessCount : depth ≤ witnesses.ncard :=
      (Nat.le_sub_of_add_le hSizeNat).trans (Set.pred_ncard_le_ncard_diff_singleton S m)
    have hp : p ≤ 1 := by
      change ENNReal.ofReal (1 - x) ≤ 1
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [hx.1])
    exact ⟨hMeasure, hMeasure.le.trans (pow_le_pow_right_of_le_one' hp hWitnessCount)⟩
