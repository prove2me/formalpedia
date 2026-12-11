-- Prove2me | Definitions.hex_8f.hex_e9.Def_StableMatchingBounds_BasicSavings_ThreePerson
-- name    : StableMatchingBounds_BasicSavings_ThreePerson
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:05:02.323439+00:00
-- url     : https://prove2.me/theorems/8fe9101f-8b81-5706-8e9a-d1b9a02ebaf4
-- title:
--   Classification of outward cones on three men
-- statement:
--   For a cone $K$ supported on exactly three men, Cone.ncard_le_two_of_support_ncard_eq_three proves $|K|\le2$. Cone.two_step_classification_of_support_ncard_eq_three considers a two-element linear extension $(\rho,\sigma)$ of $K$ and provides an intermediate stable matching. The relative partner permutations are either two distinct swaps or two equally oriented three-cycles, represented by the same permutation on $\operatorname{supp}(K)$. These are the embedded results corresponding to Lemma 5.1. The formalization transports the partner permutations to a three-element type.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/ThreePerson.lean
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/ThreePerson.lean#L262-L288, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/ThreePerson.lean#L291-L335, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/ThreePerson.lean#L12-L12, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/ThreePerson.lean#L15-L22
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.
--   Paper: Ken-ichi Kawarabayashi, Hikaru Wada, and Masataka Yoneda, A Sub-3ⁿ Upper Bound on the Number of Stable Matchings, arXiv:2611.06604v1. Lemma 5.1 (corresponding result or component), PDF page 27, https://arxiv.org/pdf/2611.06604v1#page=27

import Mathlib
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Definitions.hex_d7.hex_dc.Def_StableMatchingBounds_BasicSavings_PartnerPermutation
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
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

section

local instance instFintypePermFinOfNatNat_stableMatchingBounds : Fintype (Equiv.Perm (Fin 3)) := fintypePerm

set_option synthInstance.maxSize 1024

/-- 3人上の2回の非自明な操作を、相手に戻らない条件で分類する。 -/
private theorem classify_two_permutations :
    ∀ p q : Equiv.Perm (Fin 3), p ≠ 1 → q ≠ 1 →
      (∀ i, p i ≠ i → p (q i) ≠ i) →
      (((∃ a b : Fin 3, a ≠ b ∧ p = Equiv.swap a b) ∧
        (∃ a b : Fin 3, a ≠ b ∧ q = Equiv.swap a b) ∧ p ≠ q) ∨
        ((∀ i j, i = j ∨ p i = j ∨ p (p i) = j) ∧ p = q)) := by
  decide

/-- 3人上で相手に戻らずに非自明な操作を3回行うことはできない。 -/
private theorem no_third_permutation :
    ∀ p q r : Equiv.Perm (Fin 3), p ≠ 1 → q ≠ 1 → r ≠ 1 →
      (∀ i, p i ≠ i → p (q i) ≠ i) →
      (∀ i, q i ≠ i → q (r i) ≠ i) →
      (∀ i, p i ≠ i → p (q (r i)) ≠ i) → False := by
  decide

end

/-- 合法列の先頭を一回の実行として取り出す。その前後の状態は異なる。 -/
private theorem IsOutwardSequence.split_first
    {n : ℕ} {smp : SMP n} {dir : OutwardDirection} {M N : smp.StableMatching}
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

/-- 空の実行列は状態を変えない。 -/
private theorem IsOutwardSequence.eq_of_nil
    {n : ℕ} {smp : SMP n} {dir : OutwardDirection} {M N : smp.StableMatching}
    (h : IsOutwardSequence dir M [] N) : M = N := by
  cases dir <;> cases h <;> rfl

/-- 一回の合法な実行と、そこからの合法列をつなぐ。 -/
private theorem IsOutwardSequence.singleton_cons
    {n : ℕ} {smp : SMP n} {dir : OutwardDirection} {M N P : smp.StableMatching}
    {ρ : Rotation smp} {rs : List (Rotation smp)}
    (h : IsOutwardSequence dir M [ρ] N) (hTail : IsOutwardSequence dir N rs P) :
    IsOutwardSequence dir M (ρ :: rs) P := by
  cases dir with
  | forward =>
      cases h with
      | cons τ hEmpty =>
          have hEnd : τ.eliminate = N := IsOutwardSequence.eq_of_nil (dir := .forward) hEmpty
          rw [← hEnd] at hTail
          exact Rotation.IsEliminationSequence.cons τ hTail
  | backward =>
      cases h with
      | cons τ hEmpty =>
          have hEnd : τ.M = N := IsOutwardSequence.eq_of_nil (dir := .backward) hEmpty
          rw [← hEnd] at hTail
          exact Rotation.IsUndoSequence.cons τ hTail

/-- 状態が変わると、相手の順列は恒等順列と異なる。 -/
private theorem partnerPermutation_ne_one
    {n : ℕ} {smp : SMP n} {M N : smp.StableMatching} (h : M ≠ N) :
    partnerPermutation M N ≠ 1 := by
  intro hIdentity
  apply h
  apply StableMatching.ext_partnerOfMan
  intro m
  simpa only [hIdentity, Equiv.Perm.one_apply] using partnerOfMan_partnerPermutation M N m

/-- 相手に戻らない性質を、二つの順列の合成に移す。 -/
private theorem IsOutwardSequence.partnerPermutation_comp_ne
    {n : ℕ} {smp : SMP n} {dir : OutwardDirection} {M N P : smp.StableMatching}
    {rs ts : List (Rotation smp)}
    (h₁ : IsOutwardSequence dir M rs N) (h₂ : IsOutwardSequence dir N ts P)
    (m : smp.Man) (hm : partnerPermutation M N m ≠ m) :
    partnerPermutation M N (partnerPermutation N P m) ≠ m := by
  have hChanged : M.matching.partnerOfMan m ≠ N.matching.partnerOfMan m := by
    rw [← partnerOfMan_partnerPermutation M N m]
    exact (M.matching.equiv.injective.ne hm).symm
  intro hReturn
  have hPartners := congrArg M.matching.partnerOfMan hReturn
  rw [partnerOfMan_partnerPermutation M N, partnerOfMan_partnerPermutation N P] at hPartners
  exact h₁.partnerOfMan_ne_of_changed h₂ m hChanged hPartners.symm

/-- 一ステップの順列で動く男性は、その回転を含むコーンの support に属する。 -/
private theorem Cone.mem_support_of_partnerPermutation_ne
    {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)} {dir : OutwardDirection}
    (K : Cone D dir) {ρ : OutwardRotation D dir} (hρ : ρ ∈ K)
    {M N : smp.StableMatching} (h : IsOutwardSequence dir M [ρ.toRotation] N)
    (m : smp.Man) (hm : partnerPermutation M N m ≠ m) : m ∈ K.support :=
  ⟨ρ, hρ, (h.containsMan_iff_partnerPermutation_ne m).mpr hm⟩

/-- 3人の集合を、有限の場合分けで使う添字集合と同一視する。 -/
private noncomputable def threeMenEquiv
    {α : Type*} [Finite α] (S : Set α) (hSize : S.ncard = 3) : S ≃ Fin 3 := by
  letI : Fintype S := Fintype.ofFinite S
  apply Fintype.equivFinOfCardEq
  rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- 集合の外を固定する順列は、その集合の内外を保つ。 -/
private theorem perm_mem_iff {α : Type*} {S : Set α} (p : Equiv.Perm α)
    (h : ∀ x, p x ≠ x → x ∈ S) (x : α) : p x ∈ S ↔ x ∈ S := by
  classical
  constructor
  · intro hpx
    by_contra hx
    have hFix : p x = x := not_ne_iff.mp fun hMove => hx (h x hMove)
    exact hx (hFix ▸ hpx)
  · intro hx
    by_contra hpx
    have hFix : p (p x) = p x := not_ne_iff.mp fun hMove => hpx (h (p x) hMove)
    have hEq : p x = x := p.injective hFix
    exact hpx (hEq.symm ▸ hx)

/-- 順列を3人に制限し、その男性を Fin 3 で添字付けする。 -/
private def permOnThree {α : Type*} {S : Set α} (e : S ≃ Fin 3) (p : Equiv.Perm α)
    (h : ∀ x, p x ≠ x → x ∈ S) : Equiv.Perm (Fin 3) :=
  e.permCongr (p.subtypePerm (perm_mem_iff p h))

/-- 添字上の作用を、元の男性上の作用に戻す。 -/
private theorem permOnThree_apply {α : Type*} {S : Set α} (e : S ≃ Fin 3) (p : Equiv.Perm α)
    (h : ∀ x, p x ≠ x → x ∈ S) (i : Fin 3) :
    (e.symm (permOnThree e p h i)).val = p (e.symm i).val := by
  simp [permOnThree, Equiv.Perm.subtypePerm]

/-- 順列の値の相違は、添字付けの前後で同値である。 -/
private theorem permOnThree_ne_iff {α : Type*} {S : Set α} (e : S ≃ Fin 3) (p : Equiv.Perm α)
    (h : ∀ x, p x ≠ x → x ∈ S) (i j : Fin 3) :
    permOnThree e p h i ≠ j ↔ p (e.symm i).val ≠ (e.symm j).val := by
  rw [← permOnThree_apply e p h i]
  exact (Subtype.val_injective.comp e.symm.injective).ne_iff.symm

/-- 3人への制限で一致する順列は、元の集合上でも一致する。 -/
private theorem eq_of_permOnThree_eq {α : Type*} {S : Set α} (e : S ≃ Fin 3)
    {p q : Equiv.Perm α} (hp : ∀ x, p x ≠ x → x ∈ S) (hq : ∀ x, q x ≠ x → x ∈ S)
    (hEq : permOnThree e p hp = permOnThree e q hq) : p = q := by
  classical
  ext x
  by_cases hx : x ∈ S
  · have h := congrArg (fun f : Equiv.Perm (Fin 3) => (e.symm (f (e ⟨x, hx⟩))).val) hEq
    simpa only [permOnThree_apply, Equiv.symm_apply_apply] using h
  · exact (not_ne_iff.mp fun h => hx (hp x h)).trans
      (not_ne_iff.mp fun h => hx (hq x h)).symm

/-- 恒等順列との相違は、動く点を含む3人への制限で保たれる。 -/
private theorem permOnThree_ne_one {α : Type*} {S : Set α} (e : S ≃ Fin 3)
    {p : Equiv.Perm α} (hp : ∀ x, p x ≠ x → x ∈ S) (h : p ≠ 1) : permOnThree e p hp ≠ 1 := by
  intro hEq
  have hOne (x : α) (hx : (1 : Equiv.Perm α) x ≠ x) : x ∈ S := (hx rfl).elim
  apply h (eq_of_permOnThree_eq e hp hOne ?_)
  rw [hEq]
  ext i
  simp [permOnThree, Equiv.Perm.subtypePerm]

/-- 3人への制限で swap になる順列は、元の型でも swap である。 -/
private theorem isSwap_of_permOnThree_eq_swap {α : Type*} [DecidableEq α] {S : Set α}
    (e : S ≃ Fin 3) {p : Equiv.Perm α} (hp : ∀ x, p x ≠ x → x ∈ S)
    {i j : Fin 3} (hij : i ≠ j) (hSwap : permOnThree e p hp = Equiv.swap i j) : p.IsSwap := by
  classical
  let decode (k : Fin 3) : α := (e.symm k).val
  have hDecode : Function.Injective decode := Subtype.val_injective.comp e.symm.injective
  refine ⟨decode i, decode j, hDecode.ne hij, ?_⟩
  ext x
  by_cases hx : x ∈ S
  · let k := e ⟨x, hx⟩
    have hxk : decode k = x := by simp [decode, k]
    rw [← hxk, ← permOnThree_apply e p hp k, hSwap]
    exact (hDecode.swap_apply i j k).symm
  · have hpi : x ≠ decode i := fun h => hx (h.symm ▸ (e.symm i).property)
    have hpj : x ≠ decode j := fun h => hx (h.symm ▸ (e.symm j).property)
    rw [Equiv.swap_apply_of_ne_of_ne hpi hpj]
    exact not_ne_iff.mp fun hMove => hx (hp x hMove)

/-- 3人全体を一巡する制限順列は、元の型でもその集合上の cycle である。 -/
private theorem isCycleOn_of_permOnThree_orbit {α : Type*} [Finite α] {S : Set α}
    (e : S ≃ Fin 3) {p : Equiv.Perm α} (hp : ∀ x, p x ≠ x → x ∈ S)
    (hOrbit : ∀ i j : Fin 3, i = j ∨ permOnThree e p hp i = j ∨
      permOnThree e p hp (permOnThree e p hp i) = j) : p.IsCycleOn S := by
  have hMaps : Set.MapsTo p S S := fun x hx => (perm_mem_iff p hp x).mpr hx
  refine ⟨((Set.toFinite S).injOn_iff_bijOn_of_mapsTo hMaps).mp p.injective.injOn, ?_⟩
  intro x hx y hy
  let i := e ⟨x, hx⟩
  let j := e ⟨y, hy⟩
  have hi : (e.symm i).val = x := by simp [i]
  have hj : (e.symm j).val = y := by simp [j]
  rcases hOrbit i j with h | h | h
  · have hxy := congrArg (fun k : Fin 3 => (e.symm k).val) h
    change (e.symm i).val = (e.symm j).val at hxy
    rw [hi, hj] at hxy
    rw [← hxy]
  · refine ⟨1, ?_⟩
    have hxy := congrArg (fun k : Fin 3 => (e.symm k).val) h
    simpa only [permOnThree_apply, hi, hj, zpow_one] using hxy
  · refine ⟨2, ?_⟩
    have hxy := congrArg (fun k : Fin 3 => (e.symm k).val) h
    simpa only [permOnThree_apply, hi, hj, zpow_ofNat, pow_two, Equiv.Perm.mul_apply] using hxy

/-- 相手に戻らない条件を、3人に制限した順列の合成に移す。 -/
private theorem permOnThree_comp_ne {α : Type*} {S : Set α} (e : S ≃ Fin 3)
    {p q : Equiv.Perm α} (hp : ∀ x, p x ≠ x → x ∈ S) (hq : ∀ x, q x ≠ x → x ∈ S)
    (h : ∀ x, p x ≠ x → p (q x) ≠ x) (i : Fin 3) (hi : permOnThree e p hp i ≠ i) :
    permOnThree e p hp (permOnThree e q hq i) ≠ i := by
  apply (permOnThree_ne_iff e p hp _ _).mpr
  rw [permOnThree_apply e q hq i]
  exact h _ ((permOnThree_ne_iff e p hp i i).mp hi)

/-- support が3人なら、コーンの合法な実行列に先頭3回転は存在しない。 -/
private theorem Cone.no_three_steps
    {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)} {dir : OutwardDirection}
    (K : Cone D dir) (hSize : K.support.ncard = 3)
    {ρ σ τ : OutwardRotation D dir} (hρ : ρ ∈ K) (hσ : σ ∈ K) (hτ : τ ∈ K)
    {M N : smp.StableMatching} {rs : List (Rotation smp)}
    (h : IsOutwardSequence dir M (ρ.toRotation :: σ.toRotation :: τ.toRotation :: rs) N) :
    False := by
  obtain ⟨A, hFirst, hTail, hMA⟩ := h.split_first
  obtain ⟨B, hSecond, hTail, hAB⟩ := hTail.split_first
  obtain ⟨C, hThird, _, hBC⟩ := hTail.split_first
  let e := threeMenEquiv K.support hSize
  let p := partnerPermutation M A
  let q := partnerPermutation A B
  let r := partnerPermutation B C
  have hp := K.mem_support_of_partnerPermutation_ne hρ hFirst
  have hq := K.mem_support_of_partnerPermutation_ne hσ hSecond
  have hr := K.mem_support_of_partnerPermutation_ne hτ hThird
  let p' := permOnThree e p hp
  let q' := permOnThree e q hq
  let r' := permOnThree e r hr
  refine no_third_permutation p' q' r'
    (permOnThree_ne_one e hp (partnerPermutation_ne_one hMA))
    (permOnThree_ne_one e hq (partnerPermutation_ne_one hAB))
    (permOnThree_ne_one e hr (partnerPermutation_ne_one hBC))
    (permOnThree_comp_ne e hp hq (hFirst.partnerPermutation_comp_ne hSecond))
    (permOnThree_comp_ne e hq hr (hSecond.partnerPermutation_comp_ne hThird)) ?_
  intro i hi
  apply (permOnThree_ne_iff e p hp (q' (r' i)) i).mpr
  dsimp only [q', r']
  rw [permOnThree_apply e q hq, permOnThree_apply e r hr]
  have hCompose (x : smp.Man) : q (r x) = partnerPermutation A C x :=
    congrArg (fun f : Equiv.Perm smp.Man => f x) (partnerPermutation_trans A B C)
  rw [hCompose]
  exact hFirst.partnerPermutation_comp_ne (hSecond.singleton_cons hThird) _
    ((permOnThree_ne_iff e p hp i i).mp hi)

/-- support が3人のコーンには、高々2つの回転がある。 -/
theorem Cone.ncard_le_two_of_support_ncard_eq_three
    {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)}
    {dir : OutwardDirection} (K : Cone D dir)
    (hSize : K.support.ncard = 3) :
    (K : Set (OutwardRotation D dir)).ncard ≤ 2 := by
  classical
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
  rcases rs with _ | ⟨ρ, _ | ⟨σ, _ | ⟨τ, rs⟩⟩⟩
  · simp
  · simp
  · simp
  · exfalso
    apply K.no_three_steps hSize ((hMem ρ).mp (by simp)) ((hMem σ).mp (by simp))
      ((hMem τ).mp (by simp))
    exact K.isOutwardSequence_of_linearExtension _ hMem hOrder

/-- 3人のコーンの2ステップは、異なる2つの swap または同じ3-cycle 2回である。 -/
theorem Cone.two_step_classification_of_support_ncard_eq_three
    {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)}
    {dir : OutwardDirection} (K : Cone D dir)
    (hSize : K.support.ncard = 3)
    (ρ σ : OutwardRotation D dir)
    (hMem : ∀ τ : OutwardRotation D dir, τ ∈ [ρ, σ] ↔ τ ∈ K)
    (hOrder : ¬ σ ≤ ρ) :
    ∃ M : smp.StableMatching,
      let M₀ := StableMatching.ofRotationLowerSet D
      let M₂ := StableMatching.ofRotationLowerSet K.targetLowerSet
      let p := partnerPermutation M₀ M
      let q := partnerPermutation M M₂
      IsOutwardSequence dir M₀ [ρ.toRotation] M ∧
        IsOutwardSequence dir M [σ.toRotation] M₂ ∧
        ((p.IsSwap ∧ q.IsSwap ∧ p ≠ q) ∨ (p.IsCycleOn K.support ∧ p = q)) := by
  let M₀ := StableMatching.ofRotationLowerSet D
  let M₂ := StableMatching.ofRotationLowerSet K.targetLowerSet
  have hSeq : IsOutwardSequence dir M₀ [ρ.toRotation, σ.toRotation] M₂ :=
    K.isOutwardSequence_of_linearExtension [ρ, σ] hMem (by simpa)
  obtain ⟨M, hFirst, hTail, hM₀⟩ := hSeq.split_first
  obtain ⟨M', hSecond, hEmpty, hMM'⟩ := hTail.split_first
  have hEnd : M' = M₂ := hEmpty.eq_of_nil
  subst M'
  refine ⟨M, hFirst, hSecond, ?_⟩
  let e := threeMenEquiv K.support hSize
  let p := partnerPermutation M₀ M
  let q := partnerPermutation M M₂
  have hp := K.mem_support_of_partnerPermutation_ne ((hMem ρ).mp (by simp)) hFirst
  have hq := K.mem_support_of_partnerPermutation_ne ((hMem σ).mp (by simp)) hSecond
  let p' := permOnThree e p hp
  let q' := permOnThree e q hq
  have hCases := classify_two_permutations p' q'
    (permOnThree_ne_one e hp (partnerPermutation_ne_one hM₀))
    (permOnThree_ne_one e hq (partnerPermutation_ne_one hMM'))
    (permOnThree_comp_ne e hp hq (hFirst.partnerPermutation_comp_ne hSecond))
  rcases hCases with ⟨⟨a, b, hab, hSwapP⟩, ⟨c, d, hcd, hSwapQ⟩, hDiff⟩ | ⟨hOrbit, hSame⟩
  · refine Or.inl ⟨isSwap_of_permOnThree_eq_swap e hp hab hSwapP,
      isSwap_of_permOnThree_eq_swap e hq hcd hSwapQ, ?_⟩
    intro hEq
    apply hDiff
    change p = q at hEq
    dsimp only [p', q']
    congr
  · exact Or.inr ⟨isCycleOn_of_permOnThree_orbit e hp hOrbit, eq_of_permOnThree_eq e hp hq hSame⟩

end StableMatchingBounds


