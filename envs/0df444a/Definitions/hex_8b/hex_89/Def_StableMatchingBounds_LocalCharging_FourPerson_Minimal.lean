-- Prove2me | Definitions.hex_8b.hex_89.Def_StableMatchingBounds_LocalCharging_FourPerson_Minimal
-- name    : StableMatchingBounds_LocalCharging_FourPerson_Minimal
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:15:42.952408+00:00
-- url     : https://prove2.me/theorems/8b893695-c6ea-5226-8b7a-51f9599dfa56
-- title:
--   Minimal rotations of clean four-person cones
-- statement:
--   Defines participants, minimalRotations, and the clean, fork-type and pair-type configuration predicates. Shows how participant and support sizes constrain minimal moves, including that the minimal rotations in the clean case have two participants, and supplies the initial classification used in the charging construction.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/FourPerson/Minimal.lean
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/FourPerson/Minimal.lean#L12-L14, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/FourPerson/Minimal.lean#L17-L19, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/FourPerson/Minimal.lean#L22-L24, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/FourPerson/Minimal.lean#L27-L29
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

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
import Definitions.hex_18.hex_57.Def_StableMatchingBounds_LocalCharging_Credit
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

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

variable {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)} {dir : OutwardDirection}

/-- 外向き回転の参加者全体。 -/
def OutwardRotation.participants (ρ : OutwardRotation D dir) : Set smp.Man :=
  {m | ρ.toRotation.ContainsMan m}

/-- コーンに属する外向き順序の最小回転全体。 -/
def Cone.minimalRotations (K : Cone D dir) : Set (OutwardRotation D dir) :=
  {ρ | Minimal (· ∈ K) ρ}

/-- support が4人で、strong な男性を含まないコーン。 -/
def Cone.IsCleanFourPerson (K : Cone D dir) : Prop :=
  K.support.ncard = 4 ∧ ∀ m ∈ K.support, ¬ IsStrong D dir m

/-- 最小回転が1つの clean な4人コーン。 -/
def Cone.IsForkType (K : Cone D dir) : Prop :=
  K.IsCleanFourPerson ∧ K.minimalRotations.ncard = 1

/-- 最小回転が2つの clean な4人コーン。 -/
def Cone.IsPairType (K : Cone D dir) : Prop :=
  K.IsCleanFourPerson ∧ K.minimalRotations.ncard = 2

namespace FourPerson

/-- 参加者を共有する回転は外向き順序で比較可能である。 -/
theorem le_total_of_mem_participants {ρ σ : OutwardRotation D dir} {m : smp.Man}
    (hρ : m ∈ ρ.participants) (hσ : m ∈ σ.participants) : ρ ≤ σ ∨ σ ≤ ρ :=
  OutwardRotation.manChainIsTotal D dir m |>.total ⟨ρ, hρ⟩ ⟨σ, hσ⟩

/-- コーンに属する回転の参加者は、そのコーンの support に含まれる。 -/
theorem participants_subset_support {K : Cone D dir} {ρ : OutwardRotation D dir}
    (hρ : ρ ∈ K) : ρ.participants ⊆ K.support :=
  fun _ hm => ⟨ρ, hρ, hm⟩

/-- 回転には少なくとも2人が参加する。 -/
theorem two_le_ncard_participants (ρ : OutwardRotation D dir) : 2 ≤ ρ.participants.ncard := by
  obtain ⟨q, hq⟩ := Rotation.ExposedRotationQuotient.toRotation_surjective ρ.toRotation
  revert hq
  refine Quotient.inductionOn q ?_
  intro τ hτ
  have hMem (i : Fin τ.k) : τ.man i ∈ ρ.participants := by
    change ρ.toRotation.ContainsMan (τ.man i)
    rw [← hτ]
    exact ⟨τ.woman i, (τ.toSMEdge_isChangedPair_iff _ _).mpr ⟨i, rfl, rfl⟩⟩
  let i : Fin τ.k := ⟨0, by have := τ.hk; omega⟩
  let j : Fin τ.k := ⟨1, τ.hk⟩
  have hij : τ.man i ≠ τ.man j := fun h =>
    Nat.zero_ne_one (congrArg Fin.val (τ.man_injective h))
  have hPair : {τ.man i, τ.man j} ⊆ ρ.participants := by
    intro m hm
    rcases Set.mem_insert_iff.mp hm with rfl | hm
    · exact hMem i
    · rw [Set.mem_singleton_iff.mp hm]
      exact hMem j
  simpa [Set.ncard_pair hij] using Set.ncard_le_ncard hPair

/-- コーン内に男性の回転が k 個以上あれば、第 k 回転もコーンに属する。 -/
theorem exists_kthForMan_mem (K : Cone D dir) (m : smp.Man) {k : ℕ} (hk : 0 < k)
    (hCard : k ≤ ({ρ : OutwardRotation.ManChain D dir m | ρ.val ∈ K} : Set _).ncard) :
    ∃ τ : OutwardRotation.ManChain D dir m,
      OutwardRotation.kthForMan D dir m k = some τ ∧ τ.val ∈ K := by
  classical
  letI : Fintype (OutwardRotation.ManChain D dir m) := Fintype.ofFinite _
  let chain := OutwardRotation.manChainList D dir m
  have hLength : k ≤ chain.length := by
    have hAll := hCard.trans (Set.ncard_le_ncard
      (Set.subset_univ {ρ : OutwardRotation.ManChain D dir m | ρ.val ∈ K}))
    simpa [chain, OutwardRotation.manChainList] using hAll
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hk' : k < chain.length := hLength
  let τ := chain[k]
  have hτ : OutwardRotation.kthForMan D dir m (k + 1) = some τ :=
    List.getElem?_eq_some_iff.mpr ⟨hk', rfl⟩
  refine ⟨τ, hτ, ?_⟩
  by_contra hNot
  have hSub : {ρ : OutwardRotation.ManChain D dir m | ρ.val ∈ K} ⊂
      {ρ : OutwardRotation.ManChain D dir m | ρ.val ∈ Cone.principal τ.val} := by
    apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · intro ρ hρ
      change ρ ≤ τ
      rcases le_total_of_mem_participants ρ.property τ.property with h | h
      · exact h
      · exact (hNot (K.lower h hρ)).elim
    · intro h
      apply hNot
      change τ ∈ {ρ : OutwardRotation.ManChain D dir m | ρ.val ∈ K}
      rw [h]
      exact le_rfl
  have hLt := Set.ncard_lt_ncard hSub
  rw [Cone.ncard_manChain_kthPrincipal D dir m
    (show Cone.kthPrincipal D dir m (k + 1) = some (Cone.principal τ.val) by
      simp [Cone.kthPrincipal, hτ])] at hLt
  exact (not_lt_of_ge hCard) hLt

/-- support に属する男性の第1回転はコーンに入る。 -/
theorem exists_firstForMan_mem {K : Cone D dir} {m : smp.Man} (hm : m ∈ K.support) :
    ∃ τ : OutwardRotation.ManChain D dir m,
      OutwardRotation.kthForMan D dir m 1 = some τ ∧ τ.val ∈ K := by
  obtain ⟨ρ, hρ, hm⟩ := hm
  exact exists_kthForMan_mem K m (by decide)
    (Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨⟨ρ, hm⟩, hρ⟩))

/-- 存在する第 k 回転の主コーンの support サイズを計算する。 -/
theorem kthSupportSize_eq {m : smp.Man} {k : ℕ} {τ : OutwardRotation.ManChain D dir m}
    (hk : 0 < k) (hτ : OutwardRotation.kthForMan D dir m k = some τ) :
    Cone.kthSupportSize D dir m k = (Cone.principal τ.val).support.encard := by
  cases k with
  | zero => omega
  | succ k => simp [Cone.kthSupportSize, Cone.kthSupport, Cone.kthPrincipal, hτ]

/-- コーンの最小回転は外向き順序全体でも極小である。 -/
theorem isMin_of_mem_minimalRotations {K : Cone D dir} {ρ : OutwardRotation D dir}
    (hρ : ρ ∈ K.minimalRotations) : IsMin ρ :=
  (minimal_iff_isMin (fun _ _ h hle => K.lower hle h)).mp hρ |>.2

/-- コーンの最小回転の主コーンはその回転だけからなる。 -/
theorem principal_eq_singleton {K : Cone D dir} {ρ : OutwardRotation D dir}
    (hρ : ρ ∈ K.minimalRotations) :
    (Cone.principal ρ : Set (OutwardRotation D dir)) = {ρ} := by
  ext σ
  change σ ≤ ρ ↔ σ ∈ ({ρ} : Set (OutwardRotation D dir))
  rw [Set.mem_singleton_iff]
  exact ⟨fun h => h.antisymm (isMin_of_mem_minimalRotations hρ h), fun h => h.le⟩

/-- コーンの最小回転の主コーンの support は、その回転の参加者集合である。 -/
theorem support_principal_minimal {K : Cone D dir} {ρ : OutwardRotation D dir}
    (hρ : ρ ∈ K.minimalRotations) : (Cone.principal ρ).support = ρ.participants := by
  ext m
  change (∃ σ ∈ (Cone.principal ρ : Set (OutwardRotation D dir)), _) ↔ _
  rw [principal_eq_singleton hρ]
  simp [OutwardRotation.participants]

/-- clean なコーン内にある第1主コーンの support は高々3人である。 -/
theorem first_support_ncard_le_three {K : Cone D dir} (hK : K.IsCleanFourPerson)
    {m : smp.Man} {τ : OutwardRotation.ManChain D dir m}
    (hτ : OutwardRotation.kthForMan D dir m 1 = some τ) (hτK : τ.val ∈ K) :
    (Cone.principal τ.val).support.ncard ≤ 3 := by
  have hSub : Cone.principal τ.val ≤ K := fun _ h => K.lower h hτK
  have hSize := Set.ncard_le_ncard (Cone.support_mono hSub)
  rw [hK.1] at hSize
  by_contra! hLarge
  have hEq : (Cone.principal τ.val).support.ncard = 4 := by omega
  have hSizeFirst := kthSupportSize_eq (by decide) hτ
  rw [← (Set.toFinite _).cast_ncard_eq, hEq] at hSizeFirst
  exact hK.2 m ⟨τ.val, hτK, τ.property⟩
    ⟨by rw [hSizeFirst]; exact le_rfl, by rw [hSizeFirst]; exact WithTop.coe_lt_top 4⟩

end FourPerson

open FourPerson

private theorem minimal_participants_ncard_eq_two {K : Cone D dir}
    (hK : K.IsCleanFourPerson) {ρ : OutwardRotation D dir}
    (hρ : ρ ∈ K.minimalRotations) : ρ.participants.ncard = 2 := by
  classical
  have hρK := (show Minimal (· ∈ K) ρ from hρ).prop
  have hSub := participants_subset_support hρK
  have hLe := Set.ncard_le_ncard hSub
  rw [hK.1] at hLe
  have hTwo := two_le_ncard_participants ρ
  by_contra hNotTwo
  have hGe : 3 ≤ ρ.participants.ncard := by omega
  have hMen : ρ.participants.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  by_cases hAll : ρ.participants = K.support
  · obtain ⟨m, hm⟩ := hMen
    obtain ⟨τ, hτ, hτK⟩ := exists_firstForMan_mem (hSub hm)
    have hρτ : ρ ≤ τ.val := by
      rcases le_total_of_mem_participants hm τ.property with h | h
      · exact h
      · exact isMin_of_mem_minimalRotations hρ h
    have hAllSub : K.support ⊆ (Cone.principal τ.val).support := by
      rw [← hAll]
      exact fun x hx => ⟨ρ, hρτ, hx⟩
    have hCard := Set.ncard_le_ncard hAllSub
    have hFirst := first_support_ncard_le_three hK hτ hτK
    rw [hK.1] at hCard
    omega
  · obtain ⟨v, hvK, hvNot⟩ := (Set.ssubset_iff_exists.mp (Set.ssubset_iff_subset_ne.mpr ⟨hSub, hAll⟩)).2
    have hKSet : insert v ρ.participants = K.support := by
      apply Set.eq_of_subset_of_ncard_le (Set.insert_subset hvK hSub)
      rw [Set.ncard_insert_of_notMem hvNot, hK.1]
      omega
    obtain ⟨τ, hτ, hτK⟩ := exists_firstForMan_mem hvK
    have hV : v ∈ τ.val.participants := τ.property
    obtain ⟨u, hu, huv⟩ : ∃ u ∈ τ.val.participants, u ≠ v := by
      by_contra! h
      have hSubOne : τ.val.participants ⊆ {v} := fun u hu => Set.mem_singleton_iff.mpr (h u hu)
      have hLeOne := Set.ncard_le_ncard hSubOne
      rw [Set.ncard_singleton] at hLeOne
      have := two_le_ncard_participants τ.val
      omega
    have huρ : u ∈ ρ.participants := by
      have huK := participants_subset_support hτK hu
      rw [← hKSet, Set.mem_insert_iff] at huK
      exact huK.resolve_left huv
    have hρτ : ρ ≤ τ.val := by
      rcases le_total_of_mem_participants huρ hu with h | h
      · exact h
      · exact isMin_of_mem_minimalRotations hρ h
    have hAllSub : K.support ⊆ (Cone.principal τ.val).support := by
      rw [← hKSet]
      exact Set.insert_subset ⟨τ.val, le_rfl, hV⟩ (fun _ hx => ⟨ρ, hρτ, hx⟩)
    have hCard := Set.ncard_le_ncard hAllSub
    have hFirst := first_support_ncard_le_three hK hτ hτK
    rw [hK.1] at hCard
    omega

/-- clean な4人コーンには、参加者が互いに素な最小 swap が1つまたは2つある。 -/
theorem Cone.minimalRotations_structure (K : Cone D dir)
    (hK : K.IsCleanFourPerson) :
    (K.IsForkType ∨ K.IsPairType) ∧
    (∀ ρ ∈ K.minimalRotations, ρ.participants.ncard = 2) ∧
    (∀ ⦃ρ σ⦄, ρ ∈ K.minimalRotations → σ ∈ K.minimalRotations →
      ρ ≠ σ → Disjoint ρ.participants σ.participants) := by
  classical
  have hTwo : ∀ ρ ∈ K.minimalRotations, ρ.participants.ncard = 2 :=
    fun _ hρ => minimal_participants_ncard_eq_two hK hρ
  have hDisj : ∀ ⦃ρ σ⦄, ρ ∈ K.minimalRotations → σ ∈ K.minimalRotations →
      ρ ≠ σ → Disjoint ρ.participants σ.participants := by
    intro ρ σ hρ hσ hne
    apply Set.disjoint_left.mpr
    intro m hm hm'
    rcases le_total_of_mem_participants hm hm' with h | h
    · exact hne (h.antisymm (isMin_of_mem_minimalRotations hσ h))
    · exact hne ((isMin_of_mem_minimalRotations hρ h).antisymm h)
  refine ⟨?_, hTwo, hDisj⟩
  have hNonempty : K.support.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by rw [hK.1]; decide)
  obtain ⟨m, τ, hτ, _⟩ := hNonempty
  obtain ⟨ρ, _, hρ⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ K) τ hτ
  change ρ ∈ K.minimalRotations at hρ
  by_cases hSingleton : K.minimalRotations = {ρ}
  · exact Or.inl ⟨hK, by rw [hSingleton, Set.ncard_singleton]⟩
  have hOne : {ρ} ⊆ K.minimalRotations := Set.singleton_subset_iff.mpr hρ
  obtain ⟨σ, hσ, hσne⟩ := (Set.ssubset_iff_exists.mp
    (Set.ssubset_iff_subset_ne.mpr ⟨hOne, Ne.symm hSingleton⟩)).2
  rw [Set.mem_singleton_iff] at hσne
  have hCover : ρ.participants ∪ σ.participants = K.support := by
    apply Set.eq_of_subset_of_ncard_le
      (Set.union_subset (participants_subset_support (show Minimal (· ∈ K) ρ from hρ).prop)
        (participants_subset_support (show Minimal (· ∈ K) σ from hσ).prop))
    rw [Set.ncard_union_eq (hDisj hρ hσ (Ne.symm hσne)), hTwo ρ hρ, hTwo σ hσ, hK.1]
  have hPair : K.minimalRotations = {ρ, σ} := by
    apply Set.Subset.antisymm _ (Set.insert_subset hρ (Set.singleton_subset_iff.mpr hσ))
    intro ν hν
    by_contra! hNot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hNot
    have hνMen : ν.participants.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by rw [hTwo ν hν]; decide)
    obtain ⟨v, hv⟩ := hνMen
    have hvK := participants_subset_support (show Minimal (· ∈ K) ν from hν).prop hv
    rw [← hCover] at hvK
    exact hvK.elim
      (fun h => Set.disjoint_left.mp (hDisj hν hρ hNot.1) hv h)
      (fun h => Set.disjoint_left.mp (hDisj hν hσ hNot.2) hv h)
  exact Or.inr ⟨hK, Set.ncard_eq_two.mpr ⟨ρ, σ, (Ne.symm hσne), hPair⟩⟩

end StableMatchingBounds


