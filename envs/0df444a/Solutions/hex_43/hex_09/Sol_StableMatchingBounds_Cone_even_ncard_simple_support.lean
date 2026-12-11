-- Prove2me | solution 1 for StableMatchingBounds.Cone.even_ncard_simple_support
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:49:10.466799+00:00
-- url     : https://prove2.me/submissions/512a46fd-0060-4ef9-86ce-94a9e57ebecb

import Mathlib
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.Minimal
import Mathlib.Order.UpperLower.Principal
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation
import Definitions.hex_af.hex_fc.Def_StableMatchingBounds_AdditiveSavings_IntegratedSavings
import Definitions.hex_22.hex_c6.Def_StableMatchingBounds_AdditiveSavings_TailDeficit
import Definitions.hex_91.hex_05.Def_StableMatchingBounds_BasicSavings_Image
import Definitions.hex_d7.hex_dc.Def_StableMatchingBounds_BasicSavings_PartnerPermutation
import Definitions.hex_cf.hex_40.Def_StableMatchingBounds_BasicSavings_Simple
import Definitions.hex_8f.hex_e9.Def_StableMatchingBounds_BasicSavings_ThreePerson
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_d7.hex_c9.Def_StableMatchingBounds_LocalCharging_Assignment
import Definitions.hex_18.hex_57.Def_StableMatchingBounds_LocalCharging_Credit
import Definitions.hex_c7.hex_a0.Def_StableMatchingBounds_LocalCharging_FourPerson_Image
import Definitions.hex_8b.hex_89.Def_StableMatchingBounds_LocalCharging_FourPerson_Minimal
import Definitions.hex_d5.hex_0c.Def_StableMatchingBounds_LocalCharging_FourPerson_Structure
import Definitions.hex_7a.hex_da.Def_StableMatchingBounds_LocalCharging_Recipients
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

open StableMatching StableMatching.SMP MeasureTheory

open scoped BigOperators

namespace StableMatchingBounds

variable {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)} {dir : OutwardDirection}

open FourPerson

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory

open scoped BigOperators

open StableMatchingBounds

variable {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)} {dir : OutwardDirection}

open FourPerson


theorem solution (K : Cone D dir) :
    Even (K.support ∩ {m | IsSimple D dir m}).ncard := by
  classical
  let Swaps := {ρ : OutwardRotation D dir // ρ ∈ K.minimalRotations ∧ ρ.participants.ncard = 2}
  let Men := K.support ∩ {m | IsSimple D dir m}
  let f (x : Σ ρ : Swaps, ρ.val.participants) : Men :=
    ⟨x.2.val, participants_subset_support (show Minimal (· ∈ K) x.1.val from x.1.property.1).prop
      x.2.property, isSimple_of_mem_minimal_swap x.1.property.1 x.1.property.2 x.2.property⟩
  have hInjective : Function.Injective f := by
    rintro ⟨ρ, m⟩ ⟨σ, v⟩ he
    have hMen : m.val = v.val := congrArg Subtype.val he
    have hmσ : m.val ∈ σ.val.participants := hMen.symm ▸ v.property
    have hRotations : ρ = σ := by
      apply Subtype.ext
      rcases le_total_of_mem_participants m.property hmσ with h | h
      · exact h.antisymm (isMin_of_mem_minimalRotations σ.property.1 h)
      · exact (isMin_of_mem_minimalRotations ρ.property.1 h).antisymm h
    subst σ
    exact congrArg (Sigma.mk ρ) (Subtype.ext hMen)
  have hSurjective : Function.Surjective f := by
    intro m
    obtain ⟨τ, hτ, hτK⟩ := exists_firstForMan_mem m.property.1
    let L := Cone.principal τ.val
    have hSize : L.support.ncard = 2 := by
      have hs : Cone.kthSupportSize D dir m.val 1 = 2 := m.property.2
      rw [kthSupportSize_eq (by decide) hτ, ← (Set.toFinite _).cast_ncard_eq] at hs
      exact_mod_cast hs
    have hSingleton : (L : Set (OutwardRotation D dir)) = {τ.val} := by
      symm
      apply Set.eq_of_subset_of_ncard_le
        (Set.singleton_subset_iff.mpr (show τ.val ∈ (L : Set _) from le_rfl))
      simpa only [Set.ncard_singleton] using L.ncard_le_one_of_support_ncard_eq_two hSize
    have hMin : τ.val ∈ K.minimalRotations := by
      change Minimal (· ∈ K) τ.val
      refine minimal_iff.mpr ⟨hτK, fun σ _ hLe => ?_⟩
      change σ ∈ (L : Set _) at hLe
      rw [hSingleton, Set.mem_singleton_iff] at hLe
      exact hLe.symm
    have hTwo : τ.val.participants.ncard = 2 :=
      congrArg Set.ncard (support_principal_minimal hMin).symm |>.trans hSize
    exact ⟨⟨⟨τ.val, hMin, hTwo⟩, ⟨m.val, τ.property⟩⟩, Subtype.ext rfl⟩
  let e := Equiv.ofBijective f ⟨hInjective, hSurjective⟩
  letI : Fintype Swaps := Fintype.ofFinite Swaps
  change Even Men.ncard
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_sigma]
  have hTwo (ρ : Swaps) : Nat.card (↥ρ.val.participants) = 2 := by
    rw [Nat.card_coe_set_eq, ρ.property.2]
  simp only [hTwo, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact ⟨Fintype.card Swaps, by omega⟩
