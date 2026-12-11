-- Prove2me | Definitions.hex_17.hex_52.Def_StableMatchingBounds_BasicSavings_PointedMatching
-- name    : StableMatchingBounds_BasicSavings_PointedMatching
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:06:59.245373+00:00
-- url     : https://prove2.me/theorems/175207ec-d894-5695-ad00-447926d35506
-- title:
--   Pointed matchings and the class C equivalence
-- statement:
--   Defines PointedMatching as a downset with a distinguished man, simplicity in both directions, and directional SwapStep. pointedSimpleBothEquivC is an explicit equivalence from doubly simple pointed matchings to pointed matchings in class C for a fixed direction, preserving the distinguished man. The forward move uses the opposite direction, and the inverse reverses that swap. This supplies Lemma 5.11 and the finite frequency identities.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/PointedMatching.lean
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/PointedMatching.lean#L445-L476, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/PointedMatching.lean#L10-L12, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/PointedMatching.lean#L15-L17, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/BasicSavings/PointedMatching.lean#L19-L22
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.
--   Paper: Ken-ichi Kawarabayashi, Hikaru Wada, and Masataka Yoneda, A Sub-3ⁿ Upper Bound on the Number of Stable Matchings, arXiv:2611.06604v1. Lemma 5.11 (corresponding result or component), PDF page 31, https://arxiv.org/pdf/2611.06604v1#page=31

import Mathlib
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.UpperLower.Principal
import Definitions.hex_d7.hex_dc.Def_StableMatchingBounds_BasicSavings_PartnerPermutation
import Definitions.hex_cf.hex_40.Def_StableMatchingBounds_BasicSavings_Simple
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

/-- 下方閉集合で表した安定マッチングと、その中で指定した男性。 -/
abbrev PointedMatching (smp : SMP n) :=
  LowerSet (Rotation smp) × smp.Man

/-- 指定した男性が前進・後退の両方で simple であること。 -/
def PointedMatching.IsSimpleBoth (p : PointedMatching smp) : Prop :=
  IsSimple p.1 .forward p.2 ∧ IsSimple p.1 .backward p.2

/-- 外向きの実行を逆にたどるときの方向。 -/
private def opposite : OutwardDirection → OutwardDirection
  | .forward => .backward
  | .backward => .forward

@[simp]
private theorem opposite_opposite (dir : OutwardDirection) : opposite (opposite dir) = dir := by
  cases dir <;> rfl

/-- 一つの合法列に、同じ向きの合法列を続ける。 -/
private theorem outward_append {dir : OutwardDirection}
    {M N P : smp.StableMatching} {rs ts : List (Rotation smp)}
    (h₁ : IsOutwardSequence dir M rs N) (h₂ : IsOutwardSequence dir N ts P) :
    IsOutwardSequence dir M (rs ++ ts) P := by
  cases dir with
  | forward =>
      change Rotation.IsEliminationSequence M rs N at h₁
      induction h₁ with
      | nil => exact h₂
      | cons τ _ ih => exact Rotation.IsEliminationSequence.cons τ (ih h₂)
  | backward =>
      change Rotation.IsUndoSequence M rs N at h₁
      induction h₁ with
      | nil => exact h₂
      | cons τ _ ih => exact Rotation.IsUndoSequence.cons τ (ih h₂)

/-- 合法な取り消し列を逆順にたどると合法な除去列になる。 -/
private theorem reverse_undo
    {M N : smp.StableMatching} {rs : List (Rotation smp)}
    (h : Rotation.IsUndoSequence M rs N) :
    Rotation.IsEliminationSequence N rs.reverse M := by
  induction h with
  | nil M => exact .nil M
  | cons τ _ ih =>
      rw [List.reverse_cons]
      exact outward_append (dir := .forward) ih (.cons τ (.nil _))

/-- 一回の合法な実行は逆向きに実行できる。 -/
private theorem reverse_outward_singleton {dir : OutwardDirection}
    {M N : smp.StableMatching} {ρ : Rotation smp}
    (h : IsOutwardSequence dir M [ρ] N) : IsOutwardSequence (opposite dir) N [ρ] M := by
  cases dir
  · exact Rotation.IsEliminationSequence.reverse_isUndoSequence h
  · exact reverse_undo h

/-- 合法列が下方閉集合の間で実行するコーン。 -/
private def outwardDifference (D E : LowerSet (Rotation smp)) (dir : OutwardDirection) :
    Cone D dir := by
  cases dir with
  | forward =>
      refine ⟨{ρ | ρ.toRotation ∈ E}, ?_⟩
      intro σ ρ h hσ
      exact E.lower ((OutwardRotation.forward_le_iff ρ σ).mp h) hσ
  | backward =>
      refine ⟨{ρ | ρ.toRotation ∉ E}, ?_⟩
      intro σ ρ h hσ hρ
      exact hσ (E.lower ((OutwardRotation.backward_le_iff ρ σ).mp h) hρ)

/-- 合法列は、始点と終点の外向きの差を順に実行する。 -/
private theorem outwardSequence_difference
    (D : LowerSet (Rotation smp)) {dir : OutwardDirection} {N : smp.StableMatching}
    {rs : List (Rotation smp)}
    (h : IsOutwardSequence dir (StableMatching.ofRotationLowerSet D) rs N) :
    let K := outwardDifference D N.toRotationLowerSet dir
    (∀ ρ : Rotation smp, ρ ∈ rs ↔ ρ ∈ K.toRotationSet) ∧
      rs.Pairwise (fun ρ σ =>
        match dir with
        | .forward => ¬ σ ≤ ρ
        | .backward => ¬ ρ ≤ σ) ∧
      K.targetLowerSet = N.toRotationLowerSet := by
  cases dir with
  | forward =>
      obtain ⟨hLe, hMem, hOrder⟩ := Rotation.IsEliminationSequence.linearExtension h
      rw [StableMatching.toRotationLowerSet_ofRotationLowerSet] at hLe hMem
      have hImage (ρ : Rotation smp) :
          ρ ∈ (outwardDifference D N.toRotationLowerSet .forward).toRotationSet ↔
            ρ ∈ N.toRotationLowerSet ∧ ρ ∉ D := by
        constructor
        · rintro ⟨τ, hτ, rfl⟩
          exact ⟨hτ, (show ForwardRotation D from τ).property⟩
        · rintro ⟨hρ, hρD⟩
          exact ⟨⟨ρ, hρD⟩, hρ, rfl⟩
      refine ⟨fun ρ => (hMem ρ).trans (hImage ρ).symm, hOrder, ?_⟩
      ext ρ
      change (ρ ∈ D ∨ ρ ∈ (outwardDifference D N.toRotationLowerSet .forward).toRotationSet) ↔
        ρ ∈ N.toRotationLowerSet
      rw [hImage]
      constructor
      · rintro (hD | ⟨hN, _⟩)
        · exact hLe hD
        · exact hN
      · intro hN
        by_cases hD : ρ ∈ D
        · exact Or.inl hD
        · exact Or.inr ⟨hN, hD⟩
  | backward =>
      obtain ⟨hLe, hMem, hOrder⟩ := (reverse_undo h).linearExtension
      rw [StableMatching.toRotationLowerSet_ofRotationLowerSet] at hLe hMem
      have hImage (ρ : Rotation smp) :
          ρ ∈ (outwardDifference D N.toRotationLowerSet .backward).toRotationSet ↔
            ρ ∈ D ∧ ρ ∉ N.toRotationLowerSet := by
        constructor
        · rintro ⟨τ, hτ, rfl⟩
          exact ⟨(OrderDual.ofDual (show BackwardRotation D from τ)).property, hτ⟩
        · rintro ⟨hρ, hρN⟩
          exact ⟨OrderDual.toDual (⟨ρ, hρ⟩ : {x : Rotation smp // x ∈ D}), hρN, rfl⟩
      refine ⟨fun ρ => ?_,
        ?_, ?_⟩
      · rw [hImage, ← hMem, List.mem_reverse]
      · rwa [List.pairwise_reverse] at hOrder
      · ext ρ
        change (ρ ∈ D ∧ ρ ∉ (outwardDifference D N.toRotationLowerSet .backward).toRotationSet) ↔
          ρ ∈ N.toRotationLowerSet
        rw [hImage]
        constructor
        · rintro ⟨hD, hN⟩
          by_contra hNot
          exact hN ⟨hD, hNot⟩
        · intro hN
          exact ⟨hLe hN, fun h => h.2 hN⟩

/-- 外向き回転の元の回転ラベルは単射である。 -/
private theorem outwardLabel_injective (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
    Function.Injective (OutwardRotation.toRotation (D := D) (dir := dir)) := by
  cases dir <;> intro _ _ h <;> exact Subtype.ext h

/-- コーンに属することを、元の回転ラベルで判定する。 -/
private theorem mem_cone_iff_label_mem {D : LowerSet (Rotation smp)} {dir : OutwardDirection}
    (K : Cone D dir) (τ : OutwardRotation D dir) :
    τ ∈ K ↔ τ.toRotation ∈ K.toRotationSet := by
  constructor
  · intro hτ
    exact ⟨τ, hτ, rfl⟩
  · rintro ⟨σ, hσ, h⟩
    exact (outwardLabel_injective D dir h) ▸ hσ

/-- 主コーンの中でその男性を含む回転の個数は、m-chain での添字を与える。 -/
private theorem kthForMan_of_principal_manCard
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (τ : OutwardRotation.ManChain D dir m) {k : ℕ}
    (hCard : ({σ : OutwardRotation.ManChain D dir m |
      σ.val ∈ Cone.principal τ.val} : Set _).ncard = k) :
    OutwardRotation.kthForMan D dir m k = some τ := by
  classical
  have hMem : τ ∈ OutwardRotation.manChainList D dir m := by
    letI : Fintype (OutwardRotation.ManChain D dir m) := Fintype.ofFinite _
    simp [OutwardRotation.manChainList]
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hMem
  have hSome : OutwardRotation.kthForMan D dir m (i.val + 1) = some τ :=
    List.getElem?_eq_some_iff.mpr ⟨i.isLt, hi⟩
  have hPrincipal :
      Cone.kthPrincipal D dir m (i.val + 1) = some (Cone.principal τ.val) := by
    simp [Cone.kthPrincipal, hSome]
  have hk := (Cone.ncard_manChain_kthPrincipal D dir m hPrincipal).symm.trans hCard
  simpa only [hk] using hSome

/-- 即時実行できる回転は、自身だけからなる第1主コーンを持つ。 -/
private theorem first_of_outward_singleton
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    {N : smp.StableMatching} {ρ : Rotation smp}
    (h : IsOutwardSequence dir (StableMatching.ofRotationLowerSet D) [ρ] N)
    (hm : ρ.ContainsMan m) :
    ∃ τ : OutwardRotation.ManChain D dir m,
      τ.val.toRotation = ρ ∧ OutwardRotation.kthForMan D dir m 1 = some τ ∧
        (Cone.principal τ.val : Set (OutwardRotation D dir)) = {τ.val} ∧
        (Cone.principal τ.val).targetLowerSet = N.toRotationLowerSet := by
  let K := outwardDifference D N.toRotationLowerSet dir
  obtain ⟨hMem, _, hTarget⟩ := outwardSequence_difference D h
  obtain ⟨u, hu, hLabel⟩ := (hMem ρ).mp (by simp)
  let τ : OutwardRotation.ManChain D dir m := ⟨u, hLabel.symm ▸ hm⟩
  have hOnly (v : OutwardRotation D dir) : v ∈ K ↔ v = u := by
    rw [mem_cone_iff_label_mem K, ← hMem]
    simp only [List.mem_singleton]
    exact ⟨fun hv => outwardLabel_injective D dir (hv.trans hLabel.symm),
      fun hv => hv.symm ▸ hLabel⟩
  have hK : K = Cone.principal u := by
    ext v
    change v ∈ K ↔ v ≤ u
    exact ⟨fun hv => ((hOnly v).mp hv).symm ▸ le_rfl, fun hv => K.lower hv hu⟩
  have hCard : ({v : OutwardRotation.ManChain D dir m |
      v.val ∈ Cone.principal τ.val} : Set _).ncard = 1 := by
    change ({v : OutwardRotation.ManChain D dir m |
      v.val ∈ Cone.principal u} : Set _).ncard = 1
    rw [← hK]
    have hSet : {v : OutwardRotation.ManChain D dir m | v.val ∈ K} = {τ} := by
      ext v
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, hOnly]
      exact ⟨fun h => Subtype.ext (show v.val = τ.val from h), fun h => congrArg Subtype.val h⟩
    rw [hSet, Set.ncard_singleton]
  refine ⟨τ, hLabel, kthForMan_of_principal_manCard D dir m τ hCard, ?_, ?_⟩
  · change (Cone.principal u : Set (OutwardRotation D dir)) = {u}
    rw [← hK]
    exact Set.ext (fun v => (hOnly v).trans Set.mem_singleton_iff.symm)
  · change (Cone.principal u).targetLowerSet = N.toRotationLowerSet
    rw [← hK]
    exact hTarget

/-- 同じ男性を含む合法な2回転は、その男性の第2主コーンを尽くす。 -/
private theorem second_of_outward_pair
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    {N : smp.StableMatching} {ρ σ : Rotation smp}
    (h : IsOutwardSequence dir (StableMatching.ofRotationLowerSet D) [ρ, σ] N)
    (hρ : ρ.ContainsMan m) (hσ : σ.ContainsMan m) :
    ∃ (τ υ : OutwardRotation.ManChain D dir m),
      τ.val.toRotation = ρ ∧ υ.val.toRotation = σ ∧
      OutwardRotation.kthForMan D dir m 2 = some υ ∧
      (Cone.principal υ.val : Set (OutwardRotation D dir)) = {τ.val, υ.val} := by
  let K := outwardDifference D N.toRotationLowerSet dir
  obtain ⟨hMem, hOrder, _⟩ := outwardSequence_difference D h
  obtain ⟨u, hu, hLabelU⟩ := (hMem ρ).mp (by simp)
  obtain ⟨v, hv, hLabelV⟩ := (hMem σ).mp (by simp)
  let τ : OutwardRotation.ManChain D dir m := ⟨u, hLabelU.symm ▸ hρ⟩
  let υ : OutwardRotation.ManChain D dir m := ⟨v, hLabelV.symm ▸ hσ⟩
  have hNot : ¬ v ≤ u := by
    intro hLe
    have hRel := (List.pairwise_cons.mp hOrder).1 σ (by simp)
    cases dir with
    | forward =>
        exact hRel (by simpa only [hLabelU, hLabelV]
          using (OutwardRotation.forward_le_iff v u).mp hLe)
    | backward =>
        exact hRel (by simpa only [hLabelU, hLabelV]
          using (OutwardRotation.backward_le_iff v u).mp hLe)
  have hTotal : τ ≤ υ ∨ υ ≤ τ := total_of (· ≤ ·) τ υ
  have hLe : u ≤ v := hTotal.resolve_right hNot
  have hOnly (w : OutwardRotation D dir) : w ∈ K ↔ w = u ∨ w = v := by
    rw [mem_cone_iff_label_mem K, ← hMem]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (hw | hw)
      · exact Or.inl (outwardLabel_injective D dir (hw.trans hLabelU.symm))
      · exact Or.inr (outwardLabel_injective D dir (hw.trans hLabelV.symm))
    · rintro (hw | hw)
      · exact Or.inl (hw.symm ▸ hLabelU)
      · exact Or.inr (hw.symm ▸ hLabelV)
  have hK : K = Cone.principal v := by
    ext w
    change w ∈ K ↔ w ≤ v
    exact ⟨fun hw => ((hOnly w).mp hw).elim (fun he => he.symm ▸ hLe)
      (fun he => he.symm ▸ le_rfl), fun hw => K.lower hw hv⟩
  have hCard : ({w : OutwardRotation.ManChain D dir m |
      w.val ∈ Cone.principal υ.val} : Set _).ncard = 2 := by
    change ({w : OutwardRotation.ManChain D dir m |
      w.val ∈ Cone.principal v} : Set _).ncard = 2
    rw [← hK]
    have hSet : {w : OutwardRotation.ManChain D dir m | w.val ∈ K} = {τ, υ} := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hOnly,
        Subtype.ext_iff]
      rfl
    rw [hSet, Set.ncard_pair]
    intro he
    exact hNot (show υ ≤ τ from he ▸ le_rfl)
  refine ⟨τ, υ, hLabelU, hLabelV, kthForMan_of_principal_manCard D dir m υ hCard, ?_⟩
  change (Cone.principal v : Set (OutwardRotation D dir)) = {u, v}
  rw [← hK]
  apply Set.ext
  intro w
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact hOnly w

/-- 一回の合法な回転が swap であるとき、その参加者は交換する2人である。 -/
private theorem swap_containsMan_iff {dir : OutwardDirection} {M N : smp.StableMatching}
    {ρ : Rotation smp} {m a : smp.Man}
    (h : IsOutwardSequence dir M [ρ] N) (hne : m ≠ a)
    (hs : partnerPermutation M N = Equiv.swap m a) (x : smp.Man) :
    ρ.ContainsMan x ↔ x = m ∨ x = a := by
  rw [h.containsMan_iff_partnerPermutation_ne x, hs, Equiv.swap_apply_ne_self_iff]
  simp [hne]

/-- 下方閉集合の間を、指定した男性を含む一回の swap で移る。 -/
private def SwapStep (dir : OutwardDirection) (D E : LowerSet (Rotation smp))
    (m : smp.Man) : Prop :=
  ∃ (ρ : Rotation smp) (a : smp.Man),
    m ≠ a ∧
    IsOutwardSequence dir (StableMatching.ofRotationLowerSet D) [ρ]
      (StableMatching.ofRotationLowerSet E) ∧
    partnerPermutation (StableMatching.ofRotationLowerSet D)
      (StableMatching.ofRotationLowerSet E) = Equiv.swap m a

/-- 一回の swap を逆向きに実行すると、同じ二人の swap になる。 -/
private theorem reverse_swapStep {dir : OutwardDirection} {D E : LowerSet (Rotation smp)}
    {m : smp.Man} (h : SwapStep dir D E m) : SwapStep (opposite dir) E D m := by
  obtain ⟨ρ, a, hne, hExec, hSwap⟩ := h
  refine ⟨ρ, a, hne, reverse_outward_singleton hExec, ?_⟩
  change (partnerPermutation (StableMatching.ofRotationLowerSet D)
    (StableMatching.ofRotationLowerSet E)).symm = Equiv.swap m a
  rw [hSwap, Equiv.symm_swap]

/-- 即時実行できる swap に参加する男性は、その方向で simple である。 -/
private theorem isSimple_of_swapStep {dir : OutwardDirection} {D E : LowerSet (Rotation smp)}
    {m : smp.Man} (h : SwapStep dir D E m) : IsSimple D dir m := by
  obtain ⟨ρ, a, hne, hExec, hSwap⟩ := h
  have hParts := swap_containsMan_iff hExec hne hSwap
  obtain ⟨τ, hLabel, hFirst, hCone, _⟩ :=
    first_of_outward_singleton D dir m hExec ((hParts m).mpr (Or.inl rfl))
  have hSupport : (Cone.principal τ.val).support = {m, a} := by
    ext x
    change (∃ v ∈ (Cone.principal τ.val : Set (OutwardRotation D dir)),
      v.toRotation.ContainsMan x) ↔ x ∈ ({m, a} : Set smp.Man)
    rw [hCone]
    simp [hLabel, hParts]
  simp [IsSimple, Cone.kthSupportSize, Cone.kthSupport, Cone.kthPrincipal, hFirst, hSupport,
    Set.encard_pair hne]

/-- Simple な男性からは、すぐ実行できる swap が得られる。 -/
private theorem exists_swapStep_of_isSimple
    {D : LowerSet (Rotation smp)} {dir : OutwardDirection} {m : smp.Man}
    (h : IsSimple D dir m) : ∃ E, SwapStep dir D E m := by
  obtain ⟨τ, a, _, _, hne, hExec, hSwap⟩ := exists_first_swap_of_isSimple D dir m h
  exact ⟨(Cone.principal τ.val).targetLowerSet, τ.val.toRotation, a, hne, hExec, hSwap⟩

/-- 始点と方向を固定すると、指定した男性の即時実行可能な swap の終点は一意である。 -/
private theorem swapStep_target_unique {dir : OutwardDirection}
    {D E F : LowerSet (Rotation smp)} {m : smp.Man}
    (hE : SwapStep dir D E m) (hF : SwapStep dir D F m) : E = F := by
  obtain ⟨_, _, hneE, hExecE, hSwapE⟩ := hE
  obtain ⟨_, _, hneF, hExecF, hSwapF⟩ := hF
  have hContainsE := (swap_containsMan_iff hExecE hneE hSwapE m).mpr (Or.inl rfl)
  have hContainsF := (swap_containsMan_iff hExecF hneF hSwapF m).mpr (Or.inl rfl)
  obtain ⟨τ, _, hFirst, _, hTarget⟩ := first_of_outward_singleton D dir m hExecE hContainsE
  obtain ⟨σ, _, hFirst', _, hTarget'⟩ := first_of_outward_singleton D dir m hExecF hContainsF
  have hEq : τ = σ := Option.some.inj (hFirst.symm.trans hFirst')
  rw [hEq] at hTarget
  simpa only [StableMatching.toRotationLowerSet_ofRotationLowerSet] using hTarget.symm.trans hTarget'

/-- 同じ男性を含む連続した二回の swap があれば、その男性は始点でクラス C に属する。 -/
private theorem mem_classC_of_swapSteps {dir : OutwardDirection}
    {D E F : LowerSet (Rotation smp)} {m : smp.Man}
    (hE : SwapStep dir D E m) (hF : SwapStep dir E F m) : m ∈ classC D dir := by
  refine ⟨isSimple_of_swapStep hE, ?_⟩
  obtain ⟨ρ, a, hma, hExecE, hSwapE⟩ := hE
  obtain ⟨σ, b, hmb, hExecF, hSwapF⟩ := hF
  let M₀ := StableMatching.ofRotationLowerSet D
  let M₁ := StableMatching.ofRotationLowerSet E
  let M₂ := StableMatching.ofRotationLowerSet F
  change partnerPermutation M₀ M₁ = Equiv.swap m a at hSwapE
  change partnerPermutation M₁ M₂ = Equiv.swap m b at hSwapF
  have hPartnerE (x : smp.Man) :
      M₀.matching.partnerOfMan (Equiv.swap m a x) = M₁.matching.partnerOfMan x := by
    simpa only [hSwapE] using partnerOfMan_partnerPermutation M₀ M₁ x
  have hPartnerF (x : smp.Man) :
      M₁.matching.partnerOfMan (Equiv.swap m b x) = M₂.matching.partnerOfMan x := by
    simpa only [hSwapF] using partnerOfMan_partnerPermutation M₁ M₂ x
  have hab : a ≠ b := by
    intro he
    have hChanged : M₀.matching.partnerOfMan m ≠ M₁.matching.partnerOfMan m := by
      rw [← hPartnerE m, Equiv.swap_apply_left]
      exact M₀.matching.equiv.injective.ne hma
    have hReturn : M₂.matching.partnerOfMan m = M₀.matching.partnerOfMan m := by
      rw [← hPartnerF m, Equiv.swap_apply_left, ← he, ← hPartnerE a, Equiv.swap_apply_right]
    exact hExecE.partnerOfMan_ne_of_changed hExecF m hChanged hReturn.symm
  have hPartsE := swap_containsMan_iff hExecE hma hSwapE
  have hPartsF := swap_containsMan_iff hExecF hmb hSwapF
  have hExec : IsOutwardSequence dir M₀ [ρ, σ] M₂ := outward_append hExecE hExecF
  obtain ⟨τ, υ, hLabel, hLabel', hSecond, hCone⟩ :=
    second_of_outward_pair D dir m hExec
      ((hPartsE m).mpr (Or.inl rfl)) ((hPartsF m).mpr (Or.inl rfl))
  have hSupport : (Cone.principal υ.val).support = {m, a, b} := by
    ext x
    change (∃ v ∈ (Cone.principal υ.val : Set (OutwardRotation D dir)),
      v.toRotation.ContainsMan x) ↔ x ∈ ({m, a, b} : Set smp.Man)
    rw [hCone]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, hv | hv, hx⟩
      · rw [hv, hLabel, hPartsE] at hx
        exact hx.imp_right Or.inl
      · rw [hv, hLabel', hPartsF] at hx
        exact hx.imp_right Or.inr
    · rintro (h | h | h)
      · exact ⟨τ.val, Or.inl rfl, hLabel.symm ▸ (hPartsE x).mpr (Or.inl h)⟩
      · exact ⟨τ.val, Or.inl rfl, hLabel.symm ▸ (hPartsE x).mpr (Or.inr h)⟩
      · exact ⟨υ.val, Or.inr rfl, hLabel'.symm ▸ (hPartsF x).mpr (Or.inr h)⟩
  have hThree : ({m, a, b} : Set smp.Man).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hma, hmb]), Set.ncard_pair hab]
  have hSize : (Cone.principal υ.val).support.encard = 3 := by
    rw [hSupport, ← (Set.toFinite ({m, a, b} : Set smp.Man)).cast_ncard_eq, hThree]
    rfl
  simpa [Cone.kthSupportSize, Cone.kthSupport, Cone.kthPrincipal, hSecond] using hSize

/-- クラス C の最初の二回転を、下方閉集合の間の swap として読む。 -/
private theorem exists_swapSteps_of_mem_classC
    {dir : OutwardDirection} {D : LowerSet (Rotation smp)} {m : smp.Man}
    (h : m ∈ classC D dir) : ∃ E F, SwapStep dir D E m ∧ SwapStep dir E F m := by
  obtain ⟨τ, σ, a, b, M, _, _, _, _, hma, hmb, _, hFirst, hSecond, hSwap₁, hSwap₂⟩ :=
    exists_two_swaps_of_mem_classC D dir m h
  refine ⟨M.toRotationLowerSet, (Cone.principal σ.val).targetLowerSet, ?_, ?_⟩
  · refine ⟨τ.val.toRotation, b, hmb, ?_, ?_⟩
    · simpa only [StableMatching.ofRotationLowerSet_toRotationLowerSet] using hFirst
    · simpa only [StableMatching.ofRotationLowerSet_toRotationLowerSet] using hSwap₁
  · refine ⟨σ.val.toRotation, a, hma, ?_, ?_⟩
    · simpa only [StableMatching.ofRotationLowerSet_toRotationLowerSet] using hSecond
    · simpa only [StableMatching.ofRotationLowerSet_toRotationLowerSet] using hSwap₂

/-- 両方向で simple なとき、指定した方向でも simple である。 -/
private theorem isSimple_of_isSimpleBoth {p : PointedMatching smp} (h : p.IsSimpleBoth)
    (dir : OutwardDirection) : IsSimple p.1 dir p.2 := by
  cases dir
  · exact h.1
  · exact h.2

/-- 両方向で simple な組から、逆向きの swap で指定方向のクラス C に移る。 -/
private theorem exists_swap_to_classC (dir : OutwardDirection)
    (p : {p : PointedMatching smp // p.IsSimpleBoth}) :
    ∃ E, SwapStep (opposite dir) p.val.1 E p.val.2 ∧ p.val.2 ∈ classC E dir := by
  obtain ⟨E, hE⟩ := exists_swapStep_of_isSimple (isSimple_of_isSimpleBoth p.property (opposite dir))
  obtain ⟨F, hF⟩ := exists_swapStep_of_isSimple (isSimple_of_isSimpleBoth p.property dir)
  have hRev : SwapStep dir E p.val.1 p.val.2 := by
    simpa only [opposite_opposite] using reverse_swapStep hE
  exact ⟨E, hE, mem_classC_of_swapSteps hRev hF⟩

/-- クラス C の最初の swap を実行すると、両方向で simple な組に移る。 -/
private theorem exists_swap_to_simpleBoth (dir : OutwardDirection)
    (p : {p : PointedMatching smp // p.2 ∈ classC p.1 dir}) :
    ∃ E, SwapStep dir p.val.1 E p.val.2 ∧
      (show PointedMatching smp from (E, p.val.2)).IsSimpleBoth := by
  obtain ⟨E, F, hE, hF⟩ := exists_swapSteps_of_mem_classC p.property
  have hReverse := isSimple_of_swapStep (reverse_swapStep hE)
  have hForward := isSimple_of_swapStep hF
  refine ⟨E, hE, ?_⟩
  cases dir
  · exact ⟨hForward, hReverse⟩
  · exact ⟨hReverse, hForward⟩

/-- 両方向で simple な印付きマッチングと、指定方向のクラス C の印付きマッチングの全単射。 -/
noncomputable def pointedSimpleBothEquivC
    (smp : SMP n) (dir : OutwardDirection) :
    {p : PointedMatching smp // p.IsSimpleBoth} ≃
      {p : PointedMatching smp // p.2 ∈ classC p.1 dir} := by
  let toC (p : {p : PointedMatching smp // p.IsSimpleBoth}) :
      {p : PointedMatching smp // p.2 ∈ classC p.1 dir} :=
    ⟨(Classical.choose (exists_swap_to_classC dir p), p.val.2),
      (Classical.choose_spec (exists_swap_to_classC dir p)).2⟩
  let fromC (p : {p : PointedMatching smp // p.2 ∈ classC p.1 dir}) :
      {p : PointedMatching smp // p.IsSimpleBoth} :=
    ⟨(Classical.choose (exists_swap_to_simpleBoth dir p), p.val.2),
      (Classical.choose_spec (exists_swap_to_simpleBoth dir p)).2⟩
  have hTo (p : {p : PointedMatching smp // p.IsSimpleBoth}) :
      SwapStep (opposite dir) p.val.1 (toC p).val.1 p.val.2 :=
    (Classical.choose_spec (exists_swap_to_classC dir p)).1
  have hFrom (p : {p : PointedMatching smp // p.2 ∈ classC p.1 dir}) :
      SwapStep dir p.val.1 (fromC p).val.1 p.val.2 :=
    (Classical.choose_spec (exists_swap_to_simpleBoth dir p)).1
  refine ⟨toC, fromC, ?_, ?_⟩
  · intro p
    apply Subtype.ext
    apply Prod.ext
    · have hReverse : SwapStep dir (toC p).val.1 p.val.1 p.val.2 := by
        simpa only [opposite_opposite] using reverse_swapStep (hTo p)
      exact swapStep_target_unique (hFrom (toC p)) hReverse
    · rfl
  · intro p
    apply Subtype.ext
    apply Prod.ext
    · exact swapStep_target_unique (hTo (fromC p)) (reverse_swapStep (hFrom p))
    · rfl

end StableMatchingBounds


