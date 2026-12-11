-- Prove2me | Definitions.hex_7a.hex_da.Def_StableMatchingBounds_LocalCharging_Recipients
-- name    : StableMatchingBounds_LocalCharging_Recipients
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:18:03.605744+00:00
-- url     : https://prove2.me/theorems/7ada356f-7949-5dcf-bb8f-a739b4a809f4
-- title:
--   Existence of eligible charge recipients
-- statement:
--   Builds the support comparisons needed to locate strong recipients. The main existence results select a recipient for a non-self-sufficient simple man and for a non-self-sufficient image man respectively. The supporting lemmas compare principal cones and constrain the recipient's first support.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/Recipients.lean
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/Recipients.lean#L12-L18, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/Recipients.lean#L20-L25, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/Recipients.lean#L27-L38, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/Recipients.lean#L40-L44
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
import Definitions.hex_c7.hex_a0.Def_StableMatchingBounds_LocalCharging_FourPerson_Image
import Definitions.hex_8b.hex_89.Def_StableMatchingBounds_LocalCharging_FourPerson_Minimal
import Definitions.hex_d5.hex_0c.Def_StableMatchingBounds_LocalCharging_FourPerson_Structure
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

open FourPerson

/-- 正の添字の主コーンが存在するとき、その support を取り出せる。 -/
private theorem kthSupport_of_principal {m : smp.Man} {k : ℕ} {K : Cone D dir}
    (hk : 0 < k) (hK : Cone.kthPrincipal D dir m k = some K) :
    Cone.kthSupport D dir m k = some K.support := by
  cases k with
  | zero => omega
  | succ k => simp [Cone.kthSupport, hK]

/-- 主コーンが存在すれば、その support サイズは有限な濃度に一致する。 -/
private theorem kthSize_of_principal {m : smp.Man} {k : ℕ} {K : Cone D dir}
    (hk : 0 < k) (hK : Cone.kthPrincipal D dir m k = some K) :
    Cone.kthSupportSize D dir m k = (K.support.ncard : ℕ∞) := by
  simp only [Cone.kthSupportSize, kthSupport_of_principal hk hK]
  exact (Set.toFinite K.support).cast_ncard_eq.symm

/-- 有限のサイズ上界があれば、正の添字の主コーンが存在する。 -/
private theorem exists_kthPrincipal_of_size_le (m : smp.Man) (k : ℕ) (hk : 0 < k) (b : ℕ)
    (hSize : Cone.kthSupportSize D dir m k ≤ (b : ℕ∞)) :
    ∃ K : Cone D dir, Cone.kthPrincipal D dir m k = some K ∧ K.support.ncard ≤ b := by
  cases k with
  | zero => omega
  | succ k =>
    cases hK : Cone.kthPrincipal D dir m (k + 1) with
    | none => simp [Cone.kthSupportSize, Cone.kthSupport, hK] at hSize
    | some K =>
      rw [kthSize_of_principal (Nat.succ_pos k) hK] at hSize
      exact ⟨K, rfl, ENat.coe_le_coe.mp hSize⟩

/-- 第 k 主コーンの support には、その男性自身が含まれる。 -/
private theorem self_mem_kthPrincipal {m : smp.Man} {k : ℕ} {K : Cone D dir}
    (hK : Cone.kthPrincipal D dir m k = some K) : m ∈ K.support := by
  obtain ⟨τ, _, rfl⟩ := Option.map_eq_some_iff.mp hK
  exact ⟨τ.val, le_rfl, τ.property⟩

/-- 第1回転がコーンに入っていれば、第1主コーンの support はそのコーンの support に含まれる。 -/
private theorem first_support_subset {h : smp.Man} {τ : OutwardRotation.ManChain D dir h}
    {K : Cone D dir} (hτK : τ.val ∈ K) : (Cone.principal τ.val).support ⊆ K.support :=
  Cone.support_mono (fun _ hLe => K.lower hLe hτK)

/-- support が4人で strong を含むとき、その男性の第1 support はコーン全体の support に等しい。 -/
private theorem exists_strong_first_eq_of_not_clean (K : Cone D dir)
    (hSize : K.support.ncard = 4) (hNot : ¬ K.IsCleanFourPerson) :
    ∃ h : smp.Man, IsStrong D dir h ∧ Cone.kthSupportSize D dir h 1 ≤ 5 ∧
      Cone.kthSupport D dir h 1 = some K.support := by
  classical
  obtain ⟨h, hhK, hhStrong⟩ : ∃ h ∈ K.support, IsStrong D dir h := by
    by_contra! hNone
    exact hNot ⟨hSize, hNone⟩
  obtain ⟨τ, hτ, hτK⟩ := exists_firstForMan_mem hhK
  have hFirst : Cone.kthPrincipal D dir h 1 = some (Cone.principal τ.val) := by
    simp [Cone.kthPrincipal, hτ]
  have hCard : 4 ≤ (Cone.principal τ.val).support.ncard := by
    have hLower := hhStrong.1
    rw [kthSize_of_principal (by decide) hFirst] at hLower
    exact_mod_cast hLower
  have hEq : (Cone.principal τ.val).support = K.support :=
    Set.eq_of_subset_of_ncard_le (first_support_subset hτK) (by rwa [hSize])
  have hSupport := kthSupport_of_principal (by decide) hFirst
  rw [hEq] at hSupport
  refine ⟨h, hhStrong, ?_, hSupport⟩
  rw [kthSize_of_principal (by decide) hFirst, hEq, hSize]
  decide

/-- 5人目の男性の第1回転には、元の4人の誰かも参加する。 -/
private theorem exists_first_rotation_of_support_growth {K L : Cone D dir} (hKL : K ≤ L)
    (hK : K.support.ncard = 4) (hL : L.support.ncard = 5) :
    ∃ (h v : smp.Man) (τ : OutwardRotation.ManChain D dir h),
      h ∉ K.support ∧ v ∈ K.support ∧
      OutwardRotation.kthForMan D dir h 1 = some τ ∧ τ.val ∈ L ∧
      τ.val.toRotation.ContainsMan v := by
  classical
  have hSub := Cone.support_mono hKL
  have hDiff := Set.ncard_diff_add_ncard_of_subset hSub
  rw [hK, hL] at hDiff
  obtain ⟨h, hDiff⟩ := Set.ncard_eq_one.mp (show (L.support \ K.support).ncard = 1 by omega)
  have hh : h ∈ L.support \ K.support := by rw [hDiff]; simp
  obtain ⟨τ, hτ, hτL⟩ := exists_firstForMan_mem hh.1
  obtain ⟨v, hv, hne⟩ : ∃ v ∈ τ.val.participants, v ≠ h := by
    by_contra! hAll
    have hSub : τ.val.participants ⊆ {h} := fun v hv => Set.mem_singleton_iff.mpr (hAll v hv)
    have hOne := Set.ncard_le_ncard hSub
    rw [Set.ncard_singleton] at hOne
    have hTwo := two_le_ncard_participants τ.val
    omega
  have hvK : v ∈ K.support := by
    by_contra hvNot
    have hvDiff : v ∈ L.support \ K.support := ⟨participants_subset_support hτL hv, hvNot⟩
    rw [hDiff, Set.mem_singleton_iff] at hvDiff
    exact hne hvDiff
  exact ⟨h, v, τ, hh.2, hvK, hτ, hτL, hv⟩

/-- 第1回転が5人コーンに属するとき、その主コーンのサイズは高々5である。 -/
private theorem first_size_le_five {h : smp.Man} {τ : OutwardRotation.ManChain D dir h}
    {L : Cone D dir} (hL : L.support.ncard = 5)
    (hτ : OutwardRotation.kthForMan D dir h 1 = some τ) (hτL : τ.val ∈ L) :
    Cone.kthSupportSize D dir h 1 ≤ 5 := by
  rw [kthSupportSize_eq (by decide) hτ]
  have hSub := Set.encard_mono (first_support_subset hτL)
  rw [← (Set.toFinite L.support).cast_ncard_eq, hL] at hSub
  exact hSub

/-- 第1 support が4人から5人なら本人は strong である。 -/
private theorem strong_of_first_size_bounds {h : smp.Man}
    (hLower : 4 ≤ Cone.kthSupportSize D dir h 1)
    (hUpper : Cone.kthSupportSize D dir h 1 ≤ 5) : IsStrong D dir h :=
  ⟨hLower, hUpper.trans_lt (ENat.coe_lt_top 5)⟩

/-- fork の最小回転の参加者は、枝の第 k 主コーンにも参加する。 -/
private theorem minimal_participants_subset_of_fork_principal {K P : Cone D dir}
    (hFork : K.IsForkType) {ρ : OutwardRotation D dir} (hρ : ρ ∈ K.minimalRotations)
    {v : smp.Man} {k : ℕ} (hP : Cone.kthPrincipal D dir v k = some P) (hPK : P ≤ K) :
    ρ.participants ⊆ P.support := by
  obtain ⟨σ, _, rfl⟩ := Option.map_eq_some_iff.mp hP
  have hIn : ρ ∈ Cone.principal σ.val :=
    le_of_fork_minimal hFork hρ (hPK (show σ.val ∈ Cone.principal σ.val from le_rfl))
  exact participants_subset_support hIn

/-- fork の3人の主コーンを使って、外から来た男性の第1 support を4人以上にする。 -/
private theorem fork_support_into_first {K : Cone D dir}
    (hFork : K.IsForkType) {ρ : OutwardRotation D dir} (hρ : ρ ∈ K.minimalRotations)
    {v h : smp.Man} {τ : OutwardRotation.ManChain D dir h}
    (hvK : v ∈ K.support) (hhK : h ∉ K.support)
    (hτ : OutwardRotation.kthForMan D dir h 1 = some τ) (hv : τ.val.toRotation.ContainsMan v) :
    ∃ P : Cone D dir, P.support.ncard = 3 ∧ P ≤ K ∧
      P ≤ Cone.principal τ.val ∧ ρ.participants ⊆ P.support ∧
      4 ≤ Cone.kthSupportSize D dir h 1 := by
  obtain ⟨k, P, hk, hP, hPK, hSize⟩ := (K.fork_type_structure ρ hFork hρ).2 v hvK
  have hNot : h ∉ P.support := fun hh => hhK (Cone.support_mono hPK hh)
  obtain ⟨hSub, hLower⟩ :=
    Cone.kthPrincipal_le_first_of_not_mem_support D dir h v hk hτ hv hP hNot
  rw [hSize] at hLower
  rw [kthSize_of_principal hk hP] at hSize
  exact ⟨P, by exact_mod_cast hSize, hPK, hSub,
    minimal_participants_subset_of_fork_principal hFork hρ hP hPK, hLower⟩

/-- 自己充足でない simple な男性には、本人を第1 support に含む strong なチャージ先がある。 -/
theorem exists_chargeRecipient_of_not_selfSufficientSimple
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (hm : IsSimple D dir m) (hNot : ¬ IsSelfSufficientSimple D dir m) :
    ∃ (h : smp.Man) (S : Set smp.Man),
      IsStrong D dir h ∧ Cone.kthSupportSize D dir h 1 ≤ 5 ∧
      Cone.kthSupport D dir h 1 = some S ∧ m ∈ S := by
  classical
  have hThreeUpper : Cone.kthSupportSize D dir m 3 ≤ 4 :=
    (ENat.lt_add_one_iff (ENat.coe_ne_top 4)).mp
      (lt_of_not_ge fun h => hNot ⟨hm, Or.inl h⟩)
  have hFourUpper : Cone.kthSupportSize D dir m 4 ≤ 5 :=
    (ENat.lt_add_one_iff (ENat.coe_ne_top 5)).mp
      (lt_of_not_ge fun h => hNot ⟨hm, Or.inr h⟩)
  obtain ⟨K, hK, hKUpper⟩ := exists_kthPrincipal_of_size_le m 3 (by decide) 4 hThreeUpper
  obtain ⟨L, hL, hLUpper⟩ := exists_kthPrincipal_of_size_le m 4 (by decide) 5 hFourUpper
  have hKSize : K.support.ncard = 4 := by
    have hLower := Cone.succ_le_kthSupportSize D dir m 3
    rw [kthSize_of_principal (by decide) hK] at hLower
    exact hKUpper.antisymm (ENat.coe_le_coe.mp hLower)
  have hLSize : L.support.ncard = 5 := by
    have hLower := Cone.succ_le_kthSupportSize D dir m 4
    rw [kthSize_of_principal (by decide) hL] at hLower
    exact hLUpper.antisymm (ENat.coe_le_coe.mp hLower)
  have hmK := self_mem_kthPrincipal hK
  by_cases hClean : K.IsCleanFourPerson
  · have hKL := Cone.kthPrincipal_le_of_le D dir m (by decide) hK hL
    obtain ⟨h, v, τ, hhK, hvK, hτ, hτL, hv⟩ :=
      exists_first_rotation_of_support_growth hKL hKSize hLSize
    have hUpper := first_size_le_five hLSize hτ hτL
    let S := (Cone.principal τ.val).support
    have hSupport : Cone.kthSupport D dir h 1 = some S := by
      simp [Cone.kthSupport, Cone.kthPrincipal, hτ, S]
    obtain hFork | hPair := (K.minimalRotations_structure hClean).1
    · obtain ⟨ρ, hSingleton⟩ := Set.ncard_eq_one.mp hFork.2
      have hρ : ρ ∈ K.minimalRotations := by rw [hSingleton]; simp
      obtain ⟨c, d, _, hρMen, hKSupport⟩ := (K.fork_type_structure ρ hFork hρ).1
      obtain ⟨P, _, _, hSub, hMen, hLower⟩ := fork_support_into_first hFork hρ hvK hhK hτ hv
      have hmρ : m ∈ ρ.participants := by
        rw [hρMen]
        rw [hKSupport] at hmK
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmK ⊢
        rcases hmK with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact (Set.disjoint_left.mp (disjoint_classI_simple D dir) ⟨c, h.symm⟩ hm).elim
        · exact (Set.disjoint_left.mp (disjoint_classI_simple D dir) ⟨d, h.symm⟩ hm).elim
      exact ⟨h, S, strong_of_first_size_bounds hLower hUpper, hUpper, hSupport,
        Cone.support_mono hSub (hMen hmρ)⟩
    · have hCount := Cone.ncard_manChain_kthPrincipal D dir m hK
      obtain ⟨P, hP, hPK, hPSize⟩ := (K.pair_type_structure hPair).2
        ⟨m, hmK, hCount.ge⟩ v hvK
      have hNotMem : h ∉ P.support := fun hh => hhK (Cone.support_mono hPK hh)
      have hLower := (Cone.kthPrincipal_le_first_of_not_mem_support
        D dir h v (by decide) hτ hv hP hNotMem).2
      rw [hPSize] at hLower
      have hLowerFive : 5 ≤ Cone.kthSupportSize D dir h 1 := hLower
      have hSize : Cone.kthSupportSize D dir h 1 = 5 := hUpper.antisymm hLowerFive
      have hSSize : S.ncard = 5 := by
        have hEq := (kthSupportSize_eq (by decide) hτ).symm.trans hSize
        change S.encard = 5 at hEq
        rw [← (Set.toFinite S).cast_ncard_eq] at hEq
        exact_mod_cast hEq
      have hEq : S = L.support :=
        Set.eq_of_subset_of_ncard_le (first_support_subset hτL) (by rw [hLSize, hSSize])
      exact ⟨h, S, strong_of_first_size_bounds (le_trans (by decide) hLowerFive) hUpper,
        hUpper, hSupport, hEq.symm ▸ self_mem_kthPrincipal hL⟩
  · obtain ⟨h, hStrong, hUpper, hSupport⟩ := exists_strong_first_eq_of_not_clean K hKSize hClean
    exact ⟨h, K.support, hStrong, hUpper, hSupport, hmK⟩

/-- 自己充足でない image には、逆像と少なくとも1人の image を第1 support に含む strong なチャージ先がある。 -/
theorem exists_chargeRecipient_of_not_selfSufficientImage
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (a : classI D dir)
    (hNot : ¬ IsSelfSufficientImage D dir a.val) :
    ∃ (h : smp.Man) (S : Set smp.Man),
      IsStrong D dir h ∧ Cone.kthSupportSize D dir h 1 ≤ 5 ∧
      Cone.kthSupport D dir h 1 = some S ∧
      (preimageOfI D dir a).val ∈ S ∧ (classI D dir ∩ S).Nonempty := by
  classical
  let c := preimageOfI D dir a
  have hImage : imageOfC D dir c = a.val := imageOfC_preimageOfI D dir a
  have hTwoUpper : Cone.kthSupportSize D dir a.val 2 ≤ 4 :=
    (ENat.lt_add_one_iff (ENat.coe_ne_top 4)).mp
      (lt_of_not_ge fun h => hNot ⟨a.property, Or.inl h⟩)
  have hThreeUpper : Cone.kthSupportSize D dir a.val 3 ≤ 5 :=
    (ENat.lt_add_one_iff (ENat.coe_ne_top 5)).mp
      (lt_of_not_ge fun h => hNot ⟨a.property, Or.inr h⟩)
  obtain ⟨K, hK, hKUpper⟩ := exists_kthPrincipal_of_size_le a.val 2 (by decide) 4 hTwoUpper
  have hKSize : K.support.ncard = 4 := by
    have hLower := (kthSupportSize_imageOfC D dir c).2
    rw [hImage, kthSize_of_principal (by decide) hK] at hLower
    exact hKUpper.antisymm (ENat.coe_le_coe.mp hLower)
  have haK := self_mem_kthPrincipal hK
  have hcK : c.val ∈ K.support := by
    obtain ⟨η, hη, hηK⟩ := exists_firstForMan_mem haK
    have hA : Cone.kthPrincipal D dir a.val 1 = some (Cone.principal η.val) := by
      simp [Cone.kthPrincipal, hη]
    have hPre := kthPrincipal_imageOfC D dir c
    rw [hImage, hA] at hPre
    exact first_support_subset hηK (self_mem_kthPrincipal hPre.symm)
  by_cases hClean : K.IsCleanFourPerson
  · have hFork : K.IsForkType := by
      rcases (K.minimalRotations_structure hClean).1 with hFork | hPair
      · exact hFork
      · have hSimple := (isSimple_iff_mem_classB_or_classC D dir a.val).mpr
          ((K.pair_type_structure hPair).1 haK)
        exact (Set.disjoint_left.mp (disjoint_classI_simple D dir) a.property hSimple).elim
    obtain ⟨L, hL, hLUpper⟩ := exists_kthPrincipal_of_size_le a.val 3 (by decide) 5 hThreeUpper
    have hKL := Cone.kthPrincipal_le_of_le D dir a.val (by decide) hK hL
    have hKSub := Cone.support_mono hKL
    have hLSize : L.support.ncard = 5 := by
      by_contra hNotFive
      have hLower := Set.ncard_le_ncard hKSub
      rw [hKSize] at hLower
      have hLFour : L.support.ncard = 4 := by omega
      have hEq := Set.eq_of_subset_of_ncard_le hKSub (by rw [hKSize, hLFour])
      have hLClean : L.IsCleanFourPerson := ⟨hLFour, fun v hv => hClean.2 v (hEq.symm ▸ hv)⟩
      have hCount := Cone.ncard_manChain_kthPrincipal D dir a.val hL
      have hTwo := L.ncard_manChain_le_two_of_mem_classI a.val hLClean a.property
        (self_mem_kthPrincipal hL)
      omega
    obtain ⟨h, v, τ, hhK, hvK, hτ, hτL, hv⟩ :=
      exists_first_rotation_of_support_growth hKL hKSize hLSize
    obtain ⟨ρ, hSingleton⟩ := Set.ncard_eq_one.mp hFork.2
    have hρ : ρ ∈ K.minimalRotations := by rw [hSingleton]; simp
    obtain ⟨e, f, _, hρMen, hKSupport⟩ := (K.fork_type_structure ρ hFork hρ).1
    obtain ⟨P, hPSize, hPK, hSub, hMen, hLower⟩ := fork_support_into_first hFork hρ hvK hhK hτ hv
    have hUpper := first_size_le_five hLSize hτ hτL
    let S := (Cone.principal τ.val).support
    have hSupport : Cone.kthSupport D dir h 1 = some S := by
      simp [Cone.kthSupport, Cone.kthPrincipal, hτ, S]
    have hcρ : c.val ∈ ρ.participants := by
      rw [hKSupport] at haK
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at haK
      rcases haK with he | hf | he | hf
      · exact (Set.disjoint_left.mp (disjoint_classI_simple D dir)
          a.property (he.symm ▸ e.property.1)).elim
      · exact (Set.disjoint_left.mp (disjoint_classI_simple D dir)
          a.property (hf.symm ▸ f.property.1)).elim
      · rw [(imageOfC_injective D dir) (hImage.trans he), hρMen]
        simp
      · rw [(imageOfC_injective D dir) (hImage.trans hf), hρMen]
        simp
    have hImageP : (classI D dir ∩ P.support).Nonempty := by
      by_contra hEmpty
      have hSubset : P.support ⊆ ρ.participants := by
        intro u hu
        have huK := Cone.support_mono hPK hu
        rw [hKSupport] at huK
        rw [hρMen]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huK ⊢
        rcases huK with he | hf | he | hf
        · exact Or.inl he
        · exact Or.inr hf
        · exact (hEmpty ⟨u, ⟨e, he.symm⟩, hu⟩).elim
        · exact (hEmpty ⟨u, ⟨f, hf.symm⟩, hu⟩).elim
      have hCard := Set.ncard_le_ncard hSubset
      rw [hPSize, (K.minimalRotations_structure hClean).2.1 ρ hρ] at hCard
      omega
    obtain ⟨u, huI, huP⟩ := hImageP
    exact ⟨h, S, strong_of_first_size_bounds hLower hUpper, hUpper, hSupport,
      Cone.support_mono hSub (hMen hcρ), ⟨u, huI, Cone.support_mono hSub huP⟩⟩
  · obtain ⟨h, hStrong, hUpper, hSupport⟩ := exists_strong_first_eq_of_not_clean K hKSize hClean
    exact ⟨h, K.support, hStrong, hUpper, hSupport, hcK, ⟨a.val, a.property, haK⟩⟩

end StableMatchingBounds


