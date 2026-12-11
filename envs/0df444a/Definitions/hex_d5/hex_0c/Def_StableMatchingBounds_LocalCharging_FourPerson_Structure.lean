-- Prove2me | Definitions.hex_d5.hex_0c.Def_StableMatchingBounds_LocalCharging_FourPerson_Structure
-- name    : StableMatchingBounds_LocalCharging_FourPerson_Structure
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:16:14.204325+00:00
-- url     : https://prove2.me/theorems/d50c97d0-efd6-503b-b6a9-f7a7c21e098f
-- title:
--   The fork and pair structures of clean four-person cones
-- statement:
--   Provides the detailed fork and pair cases after the minimal-rotation classification. It identifies simple swap participants and class C branches, controls the size of a remaining cone, and provides fork_type_structure and pair_type_structure with their participant information.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/FourPerson/Structure.lean
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/FourPerson/Structure.lean#L12-L21, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/FourPerson/Structure.lean#L23-L29, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/FourPerson/Structure.lean#L31-L43, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/FourPerson/Structure.lean#L45-L53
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
import Definitions.hex_8b.hex_89.Def_StableMatchingBounds_LocalCharging_FourPerson_Minimal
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

namespace FourPerson

/-- 最小回転の各参加者にとって、その回転は第1回転である。 -/
theorem firstForMan_of_mem_minimal {K : Cone D dir} {ρ : OutwardRotation D dir}
    (hρ : ρ ∈ K.minimalRotations) {m : smp.Man} (hm : m ∈ ρ.participants) :
    OutwardRotation.kthForMan D dir m 1 = some ⟨ρ, hm⟩ := by
  obtain ⟨τ, hτ, hIn⟩ := exists_firstForMan_mem
    (show m ∈ (Cone.principal ρ).support from ⟨ρ, le_rfl, hm⟩)
  change τ.val ∈ (Cone.principal ρ : Set _) at hIn
  rw [principal_eq_singleton hρ] at hIn
  rw [hτ]
  exact congrArg some (Subtype.ext (Set.mem_singleton_iff.mp hIn))

/-- 最小 swap に参加する男性の第1 support は2人である。 -/
theorem isSimple_of_mem_minimal_swap {K : Cone D dir} {ρ : OutwardRotation D dir}
    (hρ : ρ ∈ K.minimalRotations) (hTwo : ρ.participants.ncard = 2)
    {m : smp.Man} (hm : m ∈ ρ.participants) : IsSimple D dir m := by
  rw [IsSimple, kthSupportSize_eq (by decide) (firstForMan_of_mem_minimal hρ hm),
    support_principal_minimal hρ, ← (Set.toFinite _).cast_ncard_eq, hTwo]
  rfl

/-- 二つの異なる参加回転を含むコーンには、その男性の第2回転がある。 -/
theorem exists_secondForMan_mem {K : Cone D dir} {m : smp.Man}
    {ρ σ : OutwardRotation D dir} (hρ : ρ ∈ K) (hσ : σ ∈ K)
    (hmρ : m ∈ ρ.participants) (hmσ : m ∈ σ.participants) (hne : ρ ≠ σ) :
    ∃ τ : OutwardRotation.ManChain D dir m,
      OutwardRotation.kthForMan D dir m 2 = some τ ∧ τ.val ∈ K := by
  let r : OutwardRotation.ManChain D dir m := ⟨ρ, hmρ⟩
  let s : OutwardRotation.ManChain D dir m := ⟨σ, hmσ⟩
  have hrs : r ≠ s := fun h => hne (congrArg Subtype.val h)
  have hSub : {r, s} ⊆ {τ : OutwardRotation.ManChain D dir m | τ.val ∈ K} :=
    Set.insert_subset hρ (Set.singleton_subset_iff.mpr hσ)
  apply exists_kthForMan_mem K m (by decide)
  simpa [Set.ncard_pair hrs] using Set.ncard_le_ncard hSub

/-- 唯一の最小回転はコーンのどの回転よりも先に実行できる。 -/
theorem le_of_fork_minimal {K : Cone D dir} (hK : K.IsForkType)
    {ρ σ : OutwardRotation D dir} (hρ : ρ ∈ K.minimalRotations) (hσ : σ ∈ K) :
    ρ ≤ σ := by
  obtain ⟨τ, hτ⟩ := Set.ncard_eq_one.mp hK.2
  obtain ⟨ν, hνle, hν⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ K) σ hσ
  have hν' : ν ∈ K.minimalRotations := hν
  rw [hτ, Set.mem_singleton_iff] at hρ hν'
  simpa [hρ, hν'] using hνle

/-- 回転の実行が swap なら、参加者はその2人である。 -/
private theorem participants_ncard_eq_two_of_isSwap
    {ρ : OutwardRotation D dir} {M N : smp.StableMatching}
    (h : IsOutwardSequence dir M [ρ.toRotation] N)
    (hSwap : (partnerPermutation M N).IsSwap) : ρ.participants.ncard = 2 := by
  classical
  obtain ⟨a, b, hab, hEq⟩ := hSwap
  have hPair : ρ.participants = {a, b} := by
    ext m
    change ρ.toRotation.ContainsMan m ↔ m ∈ ({a, b} : Set smp.Man)
    rw [h.containsMan_iff_partnerPermutation_ne, hEq]
    constructor
    · intro hm
      simpa using Equiv.eq_or_eq_of_swap_apply_ne_self hm
    · intro hm
      rcases Set.mem_insert_iff.mp hm with h | h
      · subst m
        simpa using hab.symm
      · rw [Set.mem_singleton_iff] at h
        subst m
        simpa using hab
  rw [hPair, Set.ncard_pair hab]

/-- fork の最小回転に参加しない男性の第1回転は、最小回転の片方の参加者との swap である。 -/
private theorem fork_branch {K : Cone D dir} (hK : K.IsForkType)
    {ρ : OutwardRotation D dir} (hρ : ρ ∈ K.minimalRotations)
    {a : smp.Man} (haK : a ∈ K.support) (ha : a ∉ ρ.participants) :
    ∃ (τ : OutwardRotation.ManChain D dir a) (c : smp.Man),
      OutwardRotation.kthForMan D dir a 1 = some τ ∧ τ.val ∈ K ∧
      c ∈ ρ.participants ∧ τ.val.participants = {a, c} ∧
      (Cone.principal τ.val : Set (OutwardRotation D dir)) = {ρ, τ.val} ∧
      (Cone.principal τ.val).support = insert a ρ.participants := by
  classical
  obtain ⟨τ, hτ, hτK⟩ := exists_firstForMan_mem haK
  let L := Cone.principal τ.val
  have hρτ := le_of_fork_minimal hK hρ hτK
  have hne : ρ ≠ τ.val := by
    intro h
    exact ha (h.symm ▸ τ.property)
  have hTwo := (K.minimalRotations_structure hK.1).2.1 ρ hρ
  have hSize := first_support_ncard_le_three hK.1 hτ hτK
  have haL : a ∈ L.support := ⟨τ.val, le_rfl, τ.property⟩
  have hρL : ρ ∈ L := hρτ
  have hSub : ρ.participants ⊆ L.support := participants_subset_support hρL
  have hSupport : insert a ρ.participants = L.support := by
    apply Set.eq_of_subset_of_ncard_le (Set.insert_subset haL hSub)
    rw [Set.ncard_insert_of_notMem ha, hTwo]
    exact hSize
  have hSizeEq : L.support.ncard = 3 := by
    rw [← hSupport, Set.ncard_insert_of_notMem ha, hTwo]
  have hPair : (L : Set (OutwardRotation D dir)) = {ρ, τ.val} := by
    symm
    apply Set.eq_of_subset_of_ncard_le
      (Set.insert_subset (show ρ ∈ (L : Set _) from hρτ)
        (Set.singleton_subset_iff.mpr (show τ.val ∈ (L : Set _) from le_rfl)))
    rw [Set.ncard_pair hne]
    exact L.ncard_le_two_of_support_ncard_eq_three hSizeEq
  have hMem (σ : OutwardRotation D dir) : σ ∈ [ρ, τ.val] ↔ σ ∈ L := by
    change σ ∈ [ρ, τ.val] ↔ σ ∈ (L : Set _)
    rw [hPair]
    simp
  obtain ⟨M, hFirst, hSecond, hCases⟩ := L.two_step_classification_of_support_ncard_eq_three
    hSizeEq ρ τ.val hMem (fun h => hne (hρτ.antisymm h))
  have hSwap : (partnerPermutation M (StableMatching.ofRotationLowerSet L.targetLowerSet)).IsSwap := by
    rcases hCases with ⟨_, hSwap, _⟩ | ⟨_, hEq⟩
    · exact hSwap
    · exfalso
      apply ha
      change ρ.toRotation.ContainsMan a
      rw [hFirst.containsMan_iff_partnerPermutation_ne, hEq,
        ← hSecond.containsMan_iff_partnerPermutation_ne]
      exact τ.property
  have hτTwo := participants_ncard_eq_two_of_isSwap hSecond hSwap
  have haτ : a ∈ τ.val.participants := τ.property
  obtain ⟨c, hc, hca⟩ := (Set.ssubset_iff_exists.mp
    (Set.ssubset_iff_subset_ne.mpr
      ⟨Set.singleton_subset_iff.mpr haτ, fun h => by
        rw [← h, Set.ncard_singleton] at hτTwo
        omega⟩)).2
  rw [Set.mem_singleton_iff] at hca
  have hcρ : c ∈ ρ.participants := by
    have hcL := participants_subset_support (show τ.val ∈ L from le_rfl) hc
    rw [← hSupport, Set.mem_insert_iff] at hcL
    exact hcL.resolve_left hca
  have hτPair : τ.val.participants = {a, c} := by
    symm
    apply Set.eq_of_subset_of_ncard_le (Set.insert_subset haτ (Set.singleton_subset_iff.mpr hc))
    rw [Set.ncard_pair (Ne.symm hca), hτTwo]
  exact ⟨τ, c, hτ, hτK, hcρ, hτPair, hPair, hSupport.symm⟩

/-- fork の2つの枝が同じ男性を共有すると、後の枝の第1 support が4人になる。 -/
private theorem fork_branches_ne {K : Cone D dir} (hK : K.IsForkType)
    {ρ : OutwardRotation D dir} {a b c d : smp.Man} (hab : a ≠ b)
    (ha : a ∉ ρ.participants) (hb : b ∉ ρ.participants)
    (hρTwo : ρ.participants.ncard = 2)
    {τ : OutwardRotation.ManChain D dir a} {σ : OutwardRotation.ManChain D dir b}
    (hτ : OutwardRotation.kthForMan D dir a 1 = some τ)
    (hσ : OutwardRotation.kthForMan D dir b 1 = some σ)
    (hτK : τ.val ∈ K) (hσK : σ.val ∈ K)
    (hτPair : τ.val.participants = {a, c}) (hσPair : σ.val.participants = {b, d})
    (hτSupport : (Cone.principal τ.val).support = insert a ρ.participants)
    (hσSupport : (Cone.principal σ.val).support = insert b ρ.participants) :
    c ≠ d := by
  intro h
  subst d
  have hFour : (insert a (insert b ρ.participants)).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (fun h => (Set.mem_insert_iff.mp h).elim hab ha),
      Set.ncard_insert_of_notMem hb, hρTwo]
  rcases le_total_of_mem_participants
    (show c ∈ τ.val.participants by rw [hτPair]; simp)
    (show c ∈ σ.val.participants by rw [hσPair]; simp) with hLe | hLe
  · have hSub : insert a (insert b ρ.participants) ⊆ (Cone.principal σ.val).support := by
      apply Set.insert_subset _ (by rw [hσSupport])
      apply Cone.support_mono (show Cone.principal τ.val ≤ Cone.principal σ.val
        from fun _ h => h.trans hLe)
      rw [hτSupport]
      exact Set.mem_insert _ _
    have hCard := Set.ncard_le_ncard hSub
    rw [hFour] at hCard
    have := first_support_ncard_le_three hK.1 hσ hσK
    omega
  · have hSub : insert a (insert b ρ.participants) ⊆ (Cone.principal τ.val).support := by
      apply Set.insert_subset (by rw [hτSupport]; exact Set.mem_insert _ _)
      rw [← hσSupport]
      exact Cone.support_mono (show Cone.principal σ.val ≤ Cone.principal τ.val
        from fun _ h => h.trans hLe)
    have hCard := Set.ncard_le_ncard hSub
    rw [hFour] at hCard
    have := first_support_ncard_le_three hK.1 hτ hτK
    omega

/-- 枝の swap に参加した最小 swap の男性はクラス C に属し、枝のもう一方が image である。 -/
private theorem fork_branch_classC {K : Cone D dir}
    {ρ : OutwardRotation D dir} (hρ : ρ ∈ K.minimalRotations)
    (hTwo : ρ.participants.ncard = 2)
    {a c : smp.Man} (ha : a ∉ ρ.participants) (hc : c ∈ ρ.participants)
    {τ : OutwardRotation.ManChain D dir a}
    (hτPair : τ.val.participants = {a, c})
    (hPair : (Cone.principal τ.val : Set (OutwardRotation D dir)) = {ρ, τ.val})
    (hSupport : (Cone.principal τ.val).support = insert a ρ.participants) :
    ∃ c' : classC D dir, c'.val = c ∧ imageOfC D dir c' = a ∧
      Cone.kthPrincipal D dir c 2 = some (Cone.principal τ.val) := by
  have hcτ : c ∈ τ.val.participants := by rw [hτPair]; simp
  have hne : ρ ≠ τ.val := by
    intro h
    exact ha (h.symm ▸ τ.property)
  have hρIn : ρ ∈ Cone.principal τ.val := by
    change ρ ∈ (Cone.principal τ.val : Set _)
    rw [hPair]
    simp
  obtain ⟨σ, hσ, hσL⟩ := exists_secondForMan_mem hρIn (show τ.val ∈ Cone.principal τ.val from le_rfl)
    hc hcτ hne
  have hFirst := firstForMan_of_mem_minimal hρ hc
  have hlt := OutwardRotation.kthForMan_lt_of_lt D dir c (by decide : 1 < 2) hFirst hσ
  have hστ : σ.val = τ.val := by
    change σ.val ∈ (Cone.principal τ.val : Set _) at hσL
    rw [hPair] at hσL
    exact (Set.mem_insert_iff.mp hσL).elim
      (fun h => (hlt.ne (Subtype.ext h.symm)).elim) Set.mem_singleton_iff.mp
  have hSize : Cone.kthSupportSize D dir c 2 = 3 := by
    rw [kthSupportSize_eq (by decide) hσ, hστ, hSupport,
      ← (Set.toFinite _).cast_ncard_eq, Set.ncard_insert_of_notMem ha, hTwo]
    rfl
  let c' : classC D dir := ⟨c, isSimple_of_mem_minimal_swap hρ hTwo hc, hSize⟩
  have hImage := imageOfC_spec D dir c'
  obtain ⟨η, hη, hEtaImage⟩ := hImage.2
  have hησ : η = σ := by
    have hη' : OutwardRotation.kthForMan D dir c 2 = some η := hη
    exact Option.some.inj (hη'.symm.trans hσ)
  have hImageMem : imageOfC D dir c' ∈ τ.val.participants := by
    rw [← hστ, ← hησ]
    exact hEtaImage
  rw [hτPair] at hImageMem
  have hEq := (Set.mem_insert_iff.mp hImageMem).resolve_right
    (fun h => hImage.1 (Set.mem_singleton_iff.mp h))
  exact ⟨c', rfl, hEq, by simp [Cone.kthPrincipal, hσ, hστ]⟩

end FourPerson

open FourPerson

/-- fork 型の最小 swap の参加者とその image が support をなし、各人に3人の主コーンがある。 -/
theorem FourPerson.fork_type_structure_with_swaps (K : Cone D dir)
    (ρ : OutwardRotation D dir) (hK : K.IsForkType)
    (hρ : ρ ∈ K.minimalRotations) :
    (∃ c d : classC D dir,
      c ≠ d ∧ ρ.participants = {c.val, d.val} ∧
      K.support = {c.val, d.val, imageOfC D dir c, imageOfC D dir d} ∧
      ∃ τ σ : OutwardRotation D dir, τ ∈ K ∧ σ ∈ K ∧
        τ.participants = {imageOfC D dir c, c.val} ∧
        σ.participants = {imageOfC D dir d, d.val} ∧
        (Cone.principal τ : Set (OutwardRotation D dir)) = {ρ, τ} ∧
        (Cone.principal σ : Set (OutwardRotation D dir)) = {ρ, σ}) ∧
    (∀ v ∈ K.support, ∃ (k : ℕ) (L : Cone D dir),
      0 < k ∧ Cone.kthPrincipal D dir v k = some L ∧ L ≤ K ∧
      Cone.kthSupportSize D dir v k = 3) := by
  classical
  have hTwo := (K.minimalRotations_structure hK.1).2.1 ρ hρ
  have hSub := participants_subset_support (show Minimal (· ∈ K) ρ from hρ).prop
  have hDiff := Set.ncard_diff_add_ncard_of_subset hSub
  rw [hK.1.1, hTwo] at hDiff
  obtain ⟨a, b, hab, hAB⟩ := Set.ncard_eq_two.mp (show (K.support \ ρ.participants).ncard = 2 by omega)
  have ha : a ∈ K.support \ ρ.participants := by rw [hAB]; simp
  have hb : b ∈ K.support \ ρ.participants := by rw [hAB]; simp
  obtain ⟨τ, c, hτ, hτK, hc, hτPair, hτCone, hτSupport⟩ := fork_branch hK hρ ha.1 ha.2
  obtain ⟨σ, d, hσ, hσK, hd, hσPair, hσCone, hσSupport⟩ := fork_branch hK hρ hb.1 hb.2
  have hcd := fork_branches_ne hK hab ha.2 hb.2 hTwo hτ hσ hτK hσK
    hτPair hσPair hτSupport hσSupport
  have hCD : ρ.participants = {c, d} := by
    symm
    apply Set.eq_of_subset_of_ncard_le (Set.insert_subset hc (Set.singleton_subset_iff.mpr hd))
    rw [hTwo, Set.ncard_pair hcd]
  obtain ⟨c', hc', hImageC, hkC⟩ := fork_branch_classC hρ hTwo ha.2 hc hτPair hτCone hτSupport
  obtain ⟨d', hd', hImageD, hkD⟩ := fork_branch_classC hρ hTwo hb.2 hd hσPair hσCone hσSupport
  have hSupport : K.support = {c, d, a, b} := by
    have hUnion := Set.union_diff_cancel hSub
    rw [hAB, hCD] at hUnion
    rw [← hUnion]
    ext x
    simp [or_comm, or_left_comm]
  refine ⟨⟨c', d', fun h => hcd (hc'.symm.trans ((congrArg Subtype.val h).trans hd')),
    by simpa [hc', hd'] using hCD, by simpa [hc', hd', hImageC, hImageD] using hSupport,
    τ.val, σ.val, hτK, hσK, by simpa [hc', hImageC] using hτPair,
    by simpa [hd', hImageD] using hσPair, hτCone, hσCone⟩, ?_⟩
  have hτSub : Cone.principal τ.val ≤ K := fun _ h => K.lower h hτK
  have hσSub : Cone.principal σ.val ≤ K := fun _ h => K.lower h hσK
  have hThreeτ : (Cone.principal τ.val).support.encard = 3 := by
    rw [hτSupport, ← (Set.toFinite _).cast_ncard_eq, Set.ncard_insert_of_notMem ha.2, hTwo]
    rfl
  have hThreeσ : (Cone.principal σ.val).support.encard = 3 := by
    rw [hσSupport, ← (Set.toFinite _).cast_ncard_eq, Set.ncard_insert_of_notMem hb.2, hTwo]
    rfl
  intro v hv
  rw [hSupport] at hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · refine ⟨2, _, by decide, hkC, hτSub, ?_⟩
    simpa [Cone.kthSupportSize, Cone.kthSupport, hkC] using hThreeτ
  · refine ⟨2, _, by decide, hkD, hσSub, ?_⟩
    simpa [Cone.kthSupportSize, Cone.kthSupport, hkD] using hThreeσ
  · exact ⟨1, _, by decide, by simp [Cone.kthPrincipal, hτ], hτSub,
      (kthSupportSize_eq (by decide) hτ).trans hThreeτ⟩
  · exact ⟨1, _, by decide, by simp [Cone.kthPrincipal, hσ], hσSub,
      (kthSupportSize_eq (by decide) hσ).trans hThreeσ⟩

/-- fork 型の最小 swap の参加者とその image が support をなし、各人に3人の主コーンがある。 -/
theorem Cone.fork_type_structure (K : Cone D dir)
    (ρ : OutwardRotation D dir) (hK : K.IsForkType)
    (hρ : ρ ∈ K.minimalRotations) :
    (∃ c d : classC D dir,
      c ≠ d ∧ ρ.participants = {c.val, d.val} ∧
      K.support = {c.val, d.val, imageOfC D dir c, imageOfC D dir d}) ∧
    (∀ v ∈ K.support, ∃ (k : ℕ) (L : Cone D dir),
      0 < k ∧ Cone.kthPrincipal D dir v k = some L ∧ L ≤ K ∧
      Cone.kthSupportSize D dir v k = 3) := by
  obtain ⟨⟨c, d, hcd, hρMen, hSupport, _⟩, hPrincipal⟩ :=
    fork_type_structure_with_swaps K ρ hK hρ
  exact ⟨⟨c, d, hcd, hρMen, hSupport⟩, hPrincipal⟩

namespace FourPerson

/-- 外向き回転は元の回転で一意に定まる。 -/
private theorem outward_injective (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
    Function.Injective (OutwardRotation.toRotation (D := D) (dir := dir)) := by
  cases dir
  · intro a b h
    exact Subtype.ext h
  · intro a b h
    exact congrArg OrderDual.toDual (Subtype.ext h :
      OrderDual.ofDual a = OrderDual.ofDual b)

/-- 実行済みの部分コーンの外にある回転を、新しい基準状態の外向き回転として表せる。 -/
private theorem exists_from_target (L : Cone D dir) (ρ : OutwardRotation D dir) (hρ : ρ ∉ L) :
    ∃ ν : OutwardRotation L.targetLowerSet dir, ν.toRotation = ρ.toRotation := by
  cases dir with
  | forward =>
    have hOutside : ρ.toRotation ∉ L.targetLowerSet := by
      rintro (h | ⟨σ, hσ, he⟩)
      · exact (show ForwardRotation D from ρ).property h
      · exact hρ ((outward_injective D .forward he) ▸ hσ)
    exact ⟨(⟨ρ.toRotation, hOutside⟩ : ForwardRotation L.targetLowerSet), rfl⟩
  | backward =>
    have hInside : ρ.toRotation ∈ L.targetLowerSet := by
      refine ⟨(OrderDual.ofDual (show BackwardRotation D from ρ)).property, ?_⟩
      rintro ⟨σ, hσ, he⟩
      exact hρ ((outward_injective D .backward he) ▸ hσ)
    exact ⟨OrderDual.toDual (⟨ρ.toRotation, hInside⟩ : {r : Rotation smp | r ∈ L.targetLowerSet}),
      rfl⟩

/-- 新しい基準状態の外向き回転は、もとの順序で未実行の回転に対応する。 -/
private theorem exists_before_target (L : Cone D dir) (ν : OutwardRotation L.targetLowerSet dir) :
    ∃ ρ : OutwardRotation D dir, ρ ∉ L ∧ ρ.toRotation = ν.toRotation := by
  cases dir with
  | forward =>
    have hOutside : ν.toRotation ∉ L.targetLowerSet :=
      (show ForwardRotation L.targetLowerSet from ν).property
    let ρ : ForwardRotation D := ⟨ν.toRotation, fun h => hOutside (Or.inl h)⟩
    exact ⟨ρ, fun h => hOutside (Or.inr ⟨ρ, h, rfl⟩), rfl⟩
  | backward =>
    have hInside : ν.toRotation ∈ L.targetLowerSet :=
      (OrderDual.ofDual (show BackwardRotation L.targetLowerSet from ν)).property
    let ρ : BackwardRotation D :=
      OrderDual.toDual (⟨ν.toRotation, hInside.1⟩ : {r : Rotation smp | r ∈ D})
    exact ⟨ρ, fun h => hInside.2 ⟨ρ, h, rfl⟩, rfl⟩

/-- 部分コーン L を実行すると、K の残りは新しい状態のコーンになる。 -/
private def remainingCone (K L : Cone D dir) : Cone L.targetLowerSet dir where
  carrier := {ν | ∃ ρ ∈ K, ρ ∉ L ∧ ρ.toRotation = ν.toRotation}
  lower' := by
    intro η ν hLe
    rintro ⟨ρ, hρK, hρL, hρ⟩
    obtain ⟨σ, hσL, hσ⟩ := exists_before_target L ν
    have hLe' : σ ≤ ρ := by
      rw [OutwardRotation.le_iff] at hLe ⊢
      cases dir <;> simp_all
    exact ⟨σ, K.lower hLe' hρK, hσL, hσ⟩

/-- 除いた部分を除く回転が高々3人に集中するなら、残りの回転は高々2つである。 -/
private theorem ncard_remaining_le_two (K L : Cone D dir) (S : Set smp.Man)
    (hSize : S.ncard ≤ 3)
    (hRest : ∀ ρ ∈ K, ρ ∉ L → ρ.participants ⊆ S) :
    ((K : Set (OutwardRotation D dir)) \ (L : Set (OutwardRotation D dir))).ncard ≤ 2 := by
  classical
  let A := (K : Set (OutwardRotation D dir)) \ (L : Set (OutwardRotation D dir))
  let R := remainingCone K L
  have hSub : R.support ⊆ S := by
    rintro m ⟨ν, ⟨ρ, hρK, hρL, hEq⟩, hm⟩
    apply hRest ρ hρK hρL
    change ρ.toRotation.ContainsMan m
    rw [hEq]
    exact hm
  have hCard : R.support.ncard ≤ 3 := (Set.ncard_le_ncard hSub).trans hSize
  have hLift (ρ : A) : ∃ ν : (R : Set (OutwardRotation L.targetLowerSet dir)), ν.val.toRotation = ρ.val.toRotation := by
    obtain ⟨ν, hν⟩ := exists_from_target L ρ.val ρ.property.2
    exact ⟨⟨ν, ρ.val, ρ.property.1, ρ.property.2, hν.symm⟩, hν⟩
  let f (ρ : A) := Classical.choose (hLift ρ)
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply outward_injective D dir
    rw [← Classical.choose_spec (hLift a), ← Classical.choose_spec (hLift b)]
    exact congrArg (fun ν : (R : Set (OutwardRotation L.targetLowerSet dir)) => ν.val.toRotation) hab
  have hAB := Nat.card_le_card_of_injective f hf
  simp only [Nat.card_coe_set_eq] at hAB
  apply hAB.trans
  by_cases hNonempty : (R : Set (OutwardRotation L.targetLowerSet dir)).Nonempty
  · obtain ⟨ρ, hρ⟩ := hNonempty
    have hLower := (two_le_ncard_participants ρ).trans
      (Set.ncard_le_ncard (participants_subset_support (K := R) hρ))
    by_cases hTwo : R.support.ncard = 2
    · exact (R.ncard_le_one_of_support_ncard_eq_two hTwo).trans (by decide)
    · exact R.ncard_le_two_of_support_ncard_eq_three (by omega)
  · rw [Set.not_nonempty_iff_eq_empty.mp hNonempty, Set.ncard_empty]
    decide

/-- 二つの最小 swap は pair 型コーンの support を分割する。 -/
private theorem pair_support_eq {K : Cone D dir} (hK : K.IsCleanFourPerson)
    {ρ σ : OutwardRotation D dir} (hρ : ρ ∈ K.minimalRotations)
    (hσ : σ ∈ K.minimalRotations) (hne : ρ ≠ σ) :
    ρ.participants ∪ σ.participants = K.support := by
  obtain ⟨_, hTwo, hDisj⟩ := K.minimalRotations_structure hK
  apply Set.eq_of_subset_of_ncard_le
    (Set.union_subset (participants_subset_support (show Minimal (· ∈ K) ρ from hρ).prop)
      (participants_subset_support (show Minimal (· ∈ K) σ from hσ).prop))
  rw [Set.ncard_union_eq (hDisj hρ hσ hne), hTwo ρ hρ, hTwo σ hσ, hK.1]

/-- 3回以上参加する男性がいるとき、各最小 swap の参加者に次の回転がある。 -/
private theorem pair_exists_second {K : Cone D dir} (hK : K.IsCleanFourPerson)
    {ρ σ : OutwardRotation D dir} (hρ : ρ ∈ K.minimalRotations)
    (hσ : σ ∈ K.minimalRotations) (hne : ρ ≠ σ)
    {m v : smp.Man} (hv : v ∈ ρ.participants)
    (hm : 3 ≤ ({τ : OutwardRotation.ManChain D dir m | τ.val ∈ K} : Set _).ncard) :
    ∃ τ : OutwardRotation.ManChain D dir v,
      OutwardRotation.kthForMan D dir v 2 = some τ ∧ τ.val ∈ K := by
  classical
  by_contra hNot
  have hρK := (show Minimal (· ∈ K) ρ from hρ).prop
  have hσK := (show Minimal (· ∈ K) σ from hσ).prop
  let L := Cone.principal ρ
  let S := K.support \ {v}
  have hS : S.ncard ≤ 3 := by
    change (K.support \ {v}).ncard ≤ 3
    rw [Set.ncard_diff_singleton_of_mem (participants_subset_support hρK hv), hK.1]
  have hRest (τ : OutwardRotation D dir) (hτ : τ ∈ K) (hτL : τ ∉ L) :
      τ.participants ⊆ S := by
    intro w hw
    refine ⟨participants_subset_support hτ hw, ?_⟩
    intro hwv
    rw [Set.mem_singleton_iff] at hwv
    subst w
    exact hNot (exists_secondForMan_mem hρK hτ hv hw (fun e =>
      hτL (show τ ≤ ρ from e.ge)))
  have hBound := ncard_remaining_le_two K L S hS hRest
  change ((K : Set _) \ (Cone.principal ρ : Set (OutwardRotation D dir))).ncard ≤ 2 at hBound
  rw [principal_eq_singleton hρ] at hBound
  let A := {τ : OutwardRotation.ManChain D dir m | τ.val ∈ K}
  let B := Subtype.val '' A
  have hCard : 3 ≤ B.ncard := by
    rw [Set.ncard_image_of_injective A Subtype.val_injective]
    exact hm
  have hBK : B ⊆ (K : Set _) := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact hτ
  by_cases hmρ : m ∈ ρ.participants
  · have hσB : σ ∉ B := by
      rintro ⟨τ, _, rfl⟩
      exact Set.disjoint_left.mp ((K.minimalRotations_structure hK).2.2 hρ hσ hne)
        hmρ τ.property
    have hSub : insert σ (B \ {ρ}) ⊆ (K : Set _) \ {ρ} :=
      Set.insert_subset ⟨hσK, by simpa using Ne.symm hne⟩ (Set.diff_subset_diff_left hBK)
    have hRestCard := Set.ncard_le_ncard hSub
    rw [Set.ncard_insert_of_notMem (fun h => hσB h.1)] at hRestCard
    have hLost := Set.ncard_le_ncard_diff_add_ncard B ({ρ} : Set (OutwardRotation D dir))
    rw [Set.ncard_singleton] at hLost
    omega
  · have hSub : B ⊆ (K : Set _) \ {ρ} := by
      rintro _ ⟨τ, hτ, rfl⟩
      refine ⟨hτ, ?_⟩
      intro h
      rw [Set.mem_singleton_iff] at h
      exact hmρ (h ▸ τ.property)
    have := Set.ncard_le_ncard hSub
    omega

/-- 第2回転を含む主コーンには、もう一方の最小 swap も含まれる。 -/
private theorem pair_second_support {K : Cone D dir} (hK : K.IsCleanFourPerson)
    {ρ σ : OutwardRotation D dir} (hρ : ρ ∈ K.minimalRotations)
    (hσ : σ ∈ K.minimalRotations) (hne : ρ ≠ σ)
    {v : smp.Man} (hv : v ∈ ρ.participants) {τ : OutwardRotation.ManChain D dir v}
    (hτ : OutwardRotation.kthForMan D dir v 2 = some τ) (hτK : τ.val ∈ K) :
    (Cone.principal τ.val).support = K.support := by
  let L := Cone.principal τ.val
  have hFirst := firstForMan_of_mem_minimal hρ hv
  have hLt := OutwardRotation.kthForMan_lt_of_lt D dir v (by decide : 1 < 2) hFirst hτ
  have hρL : ρ ∈ L := hLt.le
  have hτL : τ.val ∈ L := le_rfl
  have hSub : L ≤ K := fun _ h => K.lower h hτK
  have hCover := pair_support_eq hK hρ hσ hne
  have hσL : σ ∈ L := by
    by_contra hNot
    have hSupport : L.support ⊆ ρ.participants := by
      rintro m ⟨π, hπ, hm⟩
      have hmK := participants_subset_support (hSub hπ) hm
      rw [← hCover] at hmK
      refine hmK.resolve_right fun hσm => hNot ?_
      have hLe : σ ≤ π := by
        rcases le_total_of_mem_participants hσm hm with h | h
        · exact h
        · exact isMin_of_mem_minimalRotations hσ h
      exact L.lower hLe hπ
    have hEq := Set.Subset.antisymm hSupport (participants_subset_support hρL)
    have hTwo : L.support.ncard = 2 := hEq ▸ (K.minimalRotations_structure hK).2.1 ρ hρ
    have hOne := L.ncard_le_one_of_support_ncard_eq_two hTwo
    have hPair : {ρ, τ.val} ⊆ (L : Set _) := Set.insert_subset hρL (Set.singleton_subset_iff.mpr hτL)
    have hCard := Set.ncard_le_ncard hPair
    rw [Set.ncard_pair (show ρ ≠ τ.val from fun h => hLt.ne (Subtype.ext h))] at hCard
    omega
  apply Set.Subset.antisymm (Cone.support_mono hSub)
  rw [← hCover]
  exact Set.union_subset (participants_subset_support hρL) (participants_subset_support hσL)

end FourPerson

/-- pair 型では全員 simple で、3回参加する男性がいれば全員の第2 support は4人である。 -/
theorem Cone.pair_type_structure (K : Cone D dir) (hK : K.IsPairType) :
    (K.support ⊆ classB D dir ∪ classC D dir) ∧
    ((∃ m ∈ K.support,
      3 ≤ ({ρ : OutwardRotation.ManChain D dir m | ρ.val ∈ K} : Set _).ncard) →
      ∀ v ∈ K.support, ∃ L : Cone D dir,
        Cone.kthPrincipal D dir v 2 = some L ∧ L ≤ K ∧
        Cone.kthSupportSize D dir v 2 = 4) := by
  obtain ⟨ρ, σ, hne, hPair⟩ := Set.ncard_eq_two.mp hK.2
  have hρ : ρ ∈ K.minimalRotations := by rw [hPair]; simp
  have hσ : σ ∈ K.minimalRotations := by rw [hPair]; simp
  have hCover := pair_support_eq hK.1 hρ hσ hne
  have hTwo := (K.minimalRotations_structure hK.1).2.1
  constructor
  · intro v hv
    rw [← hCover] at hv
    exact (isSimple_iff_mem_classB_or_classC D dir v).mp
      (hv.elim (isSimple_of_mem_minimal_swap hρ (hTwo ρ hρ))
        (isSimple_of_mem_minimal_swap hσ (hTwo σ hσ)))
  · rintro ⟨m, _, hm⟩ v hv
    have hStep {α β : OutwardRotation D dir}
        (hα : α ∈ K.minimalRotations) (hβ : β ∈ K.minimalRotations)
        (hne : α ≠ β) (h : v ∈ α.participants) :
        ∃ L : Cone D dir, Cone.kthPrincipal D dir v 2 = some L ∧ L ≤ K ∧
          Cone.kthSupportSize D dir v 2 = 4 := by
      obtain ⟨τ, hτ, hτK⟩ := pair_exists_second hK.1 hα hβ hne h hm
      have hSupp := pair_second_support hK.1 hα hβ hne h hτ hτK
      refine ⟨Cone.principal τ.val, by simp [Cone.kthPrincipal, hτ], fun _ h => K.lower h hτK, ?_⟩
      rw [kthSupportSize_eq (by decide) hτ, hSupp, ← (Set.toFinite _).cast_ncard_eq, hK.1.1]
      rfl
    rw [← hCover] at hv
    exact hv.elim (hStep hρ hσ hne) (hStep hσ hρ hne.symm)

end StableMatchingBounds


