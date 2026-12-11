-- Prove2me | Definitions.hex_cf.hex_40.Def_StableMatchingBounds_BasicSavings_Simple
-- name    : StableMatchingBounds_BasicSavings_Simple
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:06:11.577354+00:00
-- url     : https://prove2.me/theorems/cf408469-4a50-58a2-9d66-bd310b60fe3e
-- title:
--   Simple men and their two basic savings classes
-- statement:
--   Defines IsSimple by first support size two, and classes B and C of simple men. Class B has extended second support size at least four, and class C has second support size three. Gives their partition, characterizes the first two-person swap, and supplies the two-swap witnesses in class C. These classes determine eligibility for the basic credits and the image correspondence.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/Simple.lean
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/Simple.lean#L11-L14, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/Simple.lean#L17-L19, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/Simple.lean#L22-L24, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/Simple.lean#L26-L38
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.UpperLower.Principal
import Definitions.hex_d7.hex_dc.Def_StableMatchingBounds_BasicSavings_PartnerPermutation
import Definitions.hex_8f.hex_e9.Def_StableMatchingBounds_BasicSavings_ThreePerson
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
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

variable {n : ℕ} {smp : SMP n}

/-- 第1主コーンの support に男性がちょうど2人いること。 -/
def IsSimple (D : LowerSet (Rotation smp)) (dir : OutwardDirection)
    (m : smp.Man) : Prop :=
  Cone.kthSupportSize D dir m 1 = 2

/-- Simple で、第2 support のサイズが4以上の男性の集合。 -/
def classB (D : LowerSet (Rotation smp)) (dir : OutwardDirection) : Set smp.Man :=
  {m | IsSimple D dir m ∧ 4 ≤ Cone.kthSupportSize D dir m 2}

/-- Simple で、第2 support のサイズが3の男性の集合。 -/
def classC (D : LowerSet (Rotation smp)) (dir : OutwardDirection) : Set smp.Man :=
  {m | IsSimple D dir m ∧ Cone.kthSupportSize D dir m 2 = 3}

/-- Simple な男性はクラス B または C に属する。 -/
theorem isSimple_iff_mem_classB_or_classC
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) :
    IsSimple D dir m ↔ m ∈ classB D dir ∨ m ∈ classC D dir := by
  constructor
  · intro hm
    have hLower : 3 ≤ Cone.kthSupportSize D dir m 2 := Cone.succ_le_kthSupportSize D dir m 2
    rcases lt_or_eq_of_le hLower with hlt | heq
    · exact Or.inl ⟨hm, (ENat.add_one_le_iff (by simp)).mpr hlt⟩
    · exact Or.inr ⟨hm, heq.symm⟩
  · rintro (hB | hC)
    · exact hB.1
    · exact hC.1

/-- 2人の外を固定する非恒等順列は、その2人の swap である。 -/
private theorem eq_swap_of_moves_in_pair {α : Type*} [DecidableEq α] [Fintype α]
    {p : Equiv.Perm α} {a b : α} (hab : a ≠ b) (hp : p ≠ 1)
    (hMoves : ∀ x, p x ≠ x → x ∈ ({a, b} : Set α)) : p = Equiv.swap a b := by
  let pair : Finset α := {a, b}
  have hSub : p.support ⊆ pair := by
    intro x hx
    simpa [pair] using hMoves x (Equiv.Perm.mem_support.mp hx)
  have hCard : pair.card ≤ p.support.card := by
    simpa [pair, hab] using Equiv.Perm.two_le_card_support_of_ne_one hp
  have hSupport : p.support = pair := Finset.eq_of_subset_of_card_le hSub hCard
  have hMoved (x : α) : p x ≠ x ↔ x = a ∨ x = b := by
    rw [← Equiv.Perm.mem_support, hSupport]
    simp [pair]
  have ha : p a ≠ a := (hMoved a).mpr (Or.inl rfl)
  have hb : p b ≠ b := (hMoved b).mpr (Or.inr rfl)
  have ha' : p a = b := ((hMoved (p a)).mp (p.injective.ne ha)).resolve_left ha
  have hb' : p b = a := ((hMoved (p b)).mp (p.injective.ne hb)).resolve_right hb
  ext x
  by_cases hxa : x = a
  · subst x
    simpa only [Equiv.swap_apply_left] using ha'
  · by_cases hxb : x = b
    · subst x
      simpa only [Equiv.swap_apply_right] using hb'
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      exact not_ne_iff.mp fun hx => ((hMoved x).mp hx).elim hxa hxb

/-- 一回の合法な実行で回転に参加する男性は、コーンの support に属する。 -/
private theorem moves_mem_cone_support
    {D : LowerSet (Rotation smp)} {dir : OutwardDirection} (K : Cone D dir)
    {ρ : OutwardRotation D dir} (hρ : ρ ∈ K) {M N : smp.StableMatching}
    (h : IsOutwardSequence dir M [ρ.toRotation] N) (x : smp.Man)
    (hx : partnerPermutation M N x ≠ x) : x ∈ K.support :=
  ⟨ρ, hρ, (h.containsMan_iff_partnerPermutation_ne x).mpr hx⟩

/-- 合法列の先頭の回転を単独の実行として取り出す。 -/
private theorem split_outward_sequence
    {dir : OutwardDirection} {M N : smp.StableMatching}
    {ρ : Rotation smp} {rs : List (Rotation smp)}
    (h : IsOutwardSequence dir M (ρ :: rs) N) :
    ∃ A : smp.StableMatching,
      IsOutwardSequence dir M [ρ] A ∧ IsOutwardSequence dir A rs N ∧ M ≠ A := by
  cases dir with
  | forward =>
      cases h with
      | cons τ hTail =>
          exact ⟨τ.eliminate, .cons τ (.nil _), hTail, τ.covBy_eliminate.lt.ne⟩
  | backward =>
      cases h with
      | cons τ hTail =>
          exact ⟨τ.M, .cons τ (.nil _), hTail, τ.covBy_eliminate.lt.ne.symm⟩

/-- 状態を変える実行の順列は恒等順列でない。 -/
private theorem partnerPermutation_ne_one_of_ne
    {M N : smp.StableMatching} (h : M ≠ N) : partnerPermutation M N ≠ 1 := by
  intro hIdentity
  apply h
  apply StableMatching.ext_partnerOfMan
  intro m
  simpa only [hIdentity, Equiv.Perm.one_apply] using partnerOfMan_partnerPermutation M N m

/-- support が2人のコーンには高々1回転が含まれる。 -/
theorem Cone.ncard_le_one_of_support_ncard_eq_two
    {D : LowerSet (Rotation smp)} {dir : OutwardDirection} (K : Cone D dir)
    (hSize : K.support.ncard = 2) : (K : Set (OutwardRotation D dir)).ncard ≤ 1 := by
  classical
  obtain ⟨a, b, hab, hSupport⟩ := Set.ncard_eq_two.mp hSize
  obtain ⟨rs, hMem, hOrder⟩ := K.exists_linearExtension
  have hNodup : rs.Nodup := by
    apply hOrder.imp
    intro ρ σ h hEq
    subst σ
    exact h le_rfl
  have hCard : (K : Set (OutwardRotation D dir)).ncard = rs.length := by
    rw [Set.ncard_eq_toFinset_card _, ← List.toFinset_card_of_nodup hNodup]
    congr 1
    ext ρ
    simp [hMem ρ]
  rw [hCard]
  rcases rs with _ | ⟨ρ, _ | ⟨σ, rs⟩⟩
  · simp
  · simp
  · exfalso
    let M₀ := StableMatching.ofRotationLowerSet D
    have hSeq : IsOutwardSequence dir M₀
        (ρ.toRotation :: σ.toRotation :: rs.map OutwardRotation.toRotation)
        (StableMatching.ofRotationLowerSet K.targetLowerSet) :=
      K.isOutwardSequence_of_linearExtension _ hMem hOrder
    obtain ⟨M₁, hFirst, hTail, h₀₁⟩ := split_outward_sequence hSeq
    obtain ⟨M₂, hSecond, _, h₁₂⟩ := split_outward_sequence hTail
    have hSwap {τ : OutwardRotation D dir} (hτ : τ ∈ K) {M N : smp.StableMatching}
        (h : IsOutwardSequence dir M [τ.toRotation] N) (hNe : M ≠ N) :
        partnerPermutation M N = Equiv.swap a b := by
      apply eq_swap_of_moves_in_pair hab (partnerPermutation_ne_one_of_ne hNe)
      rw [← hSupport]
      exact moves_mem_cone_support K hτ h
    have hP := hSwap ((hMem ρ).mp (by simp)) hFirst h₀₁
    have hQ := hSwap ((hMem σ).mp (by simp)) hSecond h₁₂
    have hPartnerP (x : smp.Man) :
        M₀.matching.partnerOfMan (Equiv.swap a b x) = M₁.matching.partnerOfMan x := by
      simpa only [hP] using partnerOfMan_partnerPermutation M₀ M₁ x
    have hPartnerQ (x : smp.Man) :
        M₁.matching.partnerOfMan (Equiv.swap a b x) = M₂.matching.partnerOfMan x := by
      simpa only [hQ] using partnerOfMan_partnerPermutation M₁ M₂ x
    have hChanged : M₀.matching.partnerOfMan a ≠ M₁.matching.partnerOfMan a := by
      rw [← hPartnerP a, Equiv.swap_apply_left]
      exact M₀.matching.equiv.injective.ne hab
    have hReturn : M₂.matching.partnerOfMan a = M₀.matching.partnerOfMan a := by
      rw [← hPartnerQ a, Equiv.swap_apply_left, ← hPartnerP b, Equiv.swap_apply_right]
    exact hFirst.partnerOfMan_ne_of_changed hSecond a hChanged hReturn.symm

/-- Simple な男性の第1主コーンは、すぐ実行できる1回の swap からなる。 -/
theorem exists_first_swap_of_isSimple
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (hm : IsSimple D dir m) :
    ∃ (τ : OutwardRotation.ManChain D dir m) (b : smp.Man),
      let K := Cone.principal τ.val
      let M₀ := StableMatching.ofRotationLowerSet D
      let M₁ := StableMatching.ofRotationLowerSet K.targetLowerSet
      OutwardRotation.kthForMan D dir m 1 = some τ ∧
        (K : Set (OutwardRotation D dir)) = {τ.val} ∧
        m ≠ b ∧
        IsOutwardSequence dir M₀ [τ.val.toRotation] M₁ ∧
        partnerPermutation M₀ M₁ = Equiv.swap m b := by
  classical
  cases hτ : OutwardRotation.kthForMan D dir m 1 with
  | none => simp [IsSimple, Cone.kthSupportSize, Cone.kthSupport, Cone.kthPrincipal, hτ] at hm
  | some τ =>
      let K := Cone.principal τ.val
      have hSize : K.support.encard = 2 := by
        simpa [IsSimple, Cone.kthSupportSize, Cone.kthSupport, Cone.kthPrincipal, hτ, K] using hm
      have hSizeNat : K.support.ncard = 2 := by
        rw [← (Set.toFinite K.support).cast_ncard_eq] at hSize
        exact_mod_cast hSize
      have hτK : τ.val ∈ K := le_rfl
      have hK : (K : Set (OutwardRotation D dir)) = {τ.val} := by
        symm
        apply Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hτK)
        simpa only [Set.ncard_singleton] using K.ncard_le_one_of_support_ncard_eq_two hSizeNat
      have hmK : m ∈ K.support := ⟨τ.val, hτK, τ.property⟩
      obtain ⟨b, hmb, hPair⟩ : ∃ b, m ≠ b ∧ K.support = {m, b} := by
        obtain ⟨a, b, hab, hPair⟩ := Set.ncard_eq_two.mp hSizeNat
        rw [hPair] at hmK
        rcases (show m = a ∨ m = b by simpa using hmK) with h | h
        · subst a
          exact ⟨b, hab, hPair⟩
        · subst b
          exact ⟨a, hab.symm, hPair.trans (Set.pair_comm a m)⟩
      let M₀ := StableMatching.ofRotationLowerSet D
      let M₁ := StableMatching.ofRotationLowerSet K.targetLowerSet
      have hExec : IsOutwardSequence dir M₀ [τ.val.toRotation] M₁ :=
        K.isOutwardSequence_of_linearExtension [τ.val]
          (fun ρ => by
            change ρ ∈ [τ.val] ↔ ρ ∈ (K : Set (OutwardRotation D dir))
            rw [hK]
            simp) (by simp)
      refine ⟨τ, b, rfl, hK, hmb, hExec, ?_⟩
      have hMoveM := (hExec.containsMan_iff_partnerPermutation_ne m).mp τ.property
      have hNe : partnerPermutation M₀ M₁ ≠ 1 := fun h => hMoveM (by rw [h]; rfl)
      apply eq_swap_of_moves_in_pair hmb hNe
      rw [← hPair]
      exact moves_mem_cone_support K hτK hExec

/-- クラス C の男性の最初の2回転は、異なる男性との swap である。 -/
theorem exists_two_swaps_of_mem_classC
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (hm : m ∈ classC D dir) :
    ∃ (τ σ : OutwardRotation.ManChain D dir m) (a b : smp.Man)
      (M₁ : smp.StableMatching),
      let K₂ := Cone.principal σ.val
      let M₀ := StableMatching.ofRotationLowerSet D
      let M₂ := StableMatching.ofRotationLowerSet K₂.targetLowerSet
      OutwardRotation.kthForMan D dir m 1 = some τ ∧
        OutwardRotation.kthForMan D dir m 2 = some σ ∧
        τ < σ ∧
        (K₂ : Set (OutwardRotation D dir)) = {τ.val, σ.val} ∧
        m ≠ a ∧ m ≠ b ∧ a ≠ b ∧
        IsOutwardSequence dir M₀ [τ.val.toRotation] M₁ ∧
        IsOutwardSequence dir M₁ [σ.val.toRotation] M₂ ∧
        partnerPermutation M₀ M₁ = Equiv.swap m b ∧
        partnerPermutation M₁ M₂ = Equiv.swap m a := by
  classical
  obtain ⟨τ, b, hτ, _, hmb, hFirst, hSwap⟩ := exists_first_swap_of_isSimple D dir m hm.1
  have hτMoves (x : smp.Man) : τ.val.toRotation.ContainsMan x → x ∈ ({m, b} : Set smp.Man) := by
    intro hx
    have hMove := (hFirst.containsMan_iff_partnerPermutation_ne x).mp hx
    rw [hSwap] at hMove
    simpa using Equiv.eq_or_eq_of_swap_apply_ne_self hMove
  have hSecondSize : Cone.kthSupportSize D dir m 2 = 3 := hm.2
  cases hσ : OutwardRotation.kthForMan D dir m 2 with
  | none =>
      simp [Cone.kthSupportSize, Cone.kthSupport, Cone.kthPrincipal, hσ] at hSecondSize
  | some σ =>
      let K₂ := Cone.principal σ.val
      have hSize : K₂.support.encard = 3 := by
        simpa [Cone.kthSupportSize, Cone.kthSupport, Cone.kthPrincipal, hσ, K₂] using hSecondSize
      have hSizeNat : K₂.support.ncard = 3 := by
        rw [← (Set.toFinite K₂.support).cast_ncard_eq] at hSize
        exact_mod_cast hSize
      have hlt : τ < σ := OutwardRotation.kthForMan_lt_of_lt D dir m (by decide) hτ hσ
      have hltVal : τ.val < σ.val := hlt
      have hK : (K₂ : Set (OutwardRotation D dir)) = {τ.val, σ.val} := by
        symm
        apply Set.eq_of_subset_of_ncard_le (ht := Set.toFinite _)
        · intro ρ hρ
          rcases (show ρ = τ.val ∨ ρ = σ.val by simpa using hρ) with rfl | rfl
          · exact hltVal.le
          · exact le_rfl
        · rw [Set.ncard_pair hltVal.ne]
          exact K₂.ncard_le_two_of_support_ncard_eq_three hSizeNat
      have hMem : ∀ ρ : OutwardRotation D dir, ρ ∈ [τ.val, σ.val] ↔ ρ ∈ K₂ :=
        fun ρ => by
          change ρ ∈ [τ.val, σ.val] ↔ ρ ∈ (K₂ : Set (OutwardRotation D dir))
          rw [hK]
          simp
      obtain ⟨M₁, hStep₁, hStep₂, hCases⟩ :=
        K₂.two_step_classification_of_support_ncard_eq_three hSizeNat τ.val σ.val hMem
          (not_le_of_gt hltVal)
      let M₀ := StableMatching.ofRotationLowerSet D
      let M₂ := StableMatching.ofRotationLowerSet K₂.targetLowerSet
      let p := partnerPermutation M₀ M₁
      let q := partnerPermutation M₁ M₂
      have hMoveM : p m ≠ m := (hStep₁.containsMan_iff_partnerPermutation_ne m).mp τ.property
      have hP : p = Equiv.swap m b :=
        eq_swap_of_moves_in_pair hmb (fun h => hMoveM (by rw [h]; rfl))
          (fun x hx => hτMoves x ((hStep₁.containsMan_iff_partnerPermutation_ne x).mpr hx))
      change (p.IsSwap ∧ q.IsSwap ∧ p ≠ q) ∨ (p.IsCycleOn K₂.support ∧ p = q) at hCases
      rcases hCases with ⟨_, hQSwap, hPQ⟩ | ⟨hCycle, _⟩
      · have hQMoveM : q m ≠ m := (hStep₂.containsMan_iff_partnerPermutation_ne m).mp σ.property
        obtain ⟨a, hma, hQ⟩ : ∃ a, m ≠ a ∧ q = Equiv.swap m a := by
          obtain ⟨c, d, hcd, hQ⟩ := hQSwap
          rw [hQ] at hQMoveM
          rcases Equiv.eq_or_eq_of_swap_apply_ne_self hQMoveM with h | h
          · subst c
            exact ⟨d, hcd, hQ⟩
          · subst d
            exact ⟨c, hcd.symm, hQ.trans (Equiv.swap_comm c m)⟩
        have hab : a ≠ b := by
          intro h
          apply hPQ
          rw [hP, hQ, h]
        exact ⟨τ, σ, a, b, M₁, hτ, rfl, hlt, hK, hma, hmb, hab, hStep₁, hStep₂, hP, hQ⟩
      · exfalso
        have hNontrivial : K₂.support.Nontrivial := Set.one_lt_encard_iff_nontrivial.mp
          (by rw [hSize]; norm_num)
        have hSub : K₂.support ⊆ ({m, b} : Set smp.Man) :=
          fun x hx => hτMoves x ((hStep₁.containsMan_iff_partnerPermutation_ne x).mpr
            (hCycle.apply_ne hNontrivial hx))
        have hCard := Set.ncard_le_ncard hSub
        rw [hSizeNat, Set.ncard_pair hmb] at hCard
        omega

end StableMatchingBounds


