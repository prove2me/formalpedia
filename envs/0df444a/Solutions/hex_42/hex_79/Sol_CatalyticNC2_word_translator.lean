-- Prove2me | solution 1 for CatalyticNC2.word_translator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:39:18.574834+00:00
-- url     : https://prove2.me/submissions/50069b34-b462-404f-ad3b-6968b0b133f5

import Mathlib
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Theorems.hex_6f.hex_a2.Thm_CatalyticNC2_pivot_identity
import Theorems.hex_37.hex_7e.Thm_CatalyticNC2_glue_bilinear
import Theorems.hex_a4.hex_78.Thm_CatalyticNC2_schedule_restores
open CatalyticNC2

namespace CatalyticNC2.Sol_word_translator
open Finset

variable {w W : ℕ}

theorem sumOver_congr {J : Finset (Fin (w + 1))} {s : CutStates w W} {F G : Table w W}
    (h : ∀ t : CutStates w W, (∀ c, c ∉ J → t c = s c) → F t = G t) :
    sumOver J s F = sumOver J s G := by
  unfold sumOver
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs with ht
  · exact h t ht
  · rfl

theorem sumOver_reparam (J : Finset (Fin (w + 1))) (s s' : CutStates w W) (F : Table w W) :
    sumOver J s F = sumOver J s' (fun t => F (fun c => if c ∈ J then t c else s c)) := by
  unfold sumOver
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun t c => if c ∈ J then t c else s' c)
    (fun t c => if c ∈ J then t c else s c) ?_ ?_ ?_ ?_ ?_
  · intro t _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro c hc
    simp only [hc, if_false]
  · intro t _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro c hc
    simp only [hc, if_false]
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    funext c
    by_cases hc : c ∈ J
    · simp only [hc, if_true]
    · simp only [hc, if_false]
      exact (ht c hc).symm
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    funext c
    by_cases hc : c ∈ J
    · simp only [hc, if_true]
    · simp only [hc, if_false]
      exact (ht c hc).symm
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    congr 1
    funext c
    by_cases hc : c ∈ J
    · simp only [hc, if_true]
    · simp only [hc, if_false]
      exact ht c hc

theorem sumOver_eq_of (J : Finset (Fin (w + 1))) (s s' : CutStates w W) (F : Table w W)
    (h : ∀ t t' : CutStates w W, (∀ c ∈ J, t c = t' c) → (∀ c, c ∉ J → t c = s c) →
      (∀ c, c ∉ J → t' c = s' c) → F t = F t') :
    sumOver J s F = sumOver J s' F := by
  rw [sumOver_reparam J s s' F]
  refine sumOver_congr fun t ht => ?_
  refine h _ t (fun c hc => by simp only [hc, if_true]) (fun c hc => by simp only [hc, if_false])
    ht

theorem livesOn_trueTable (M : Fin w → Matrix (Fin W) (Fin W) (ZMod 2)) (X : Finset (Fin w)) :
    LivesOn (trueTable M X) X := by
  intro s s' h
  unfold trueTable
  refine sumOver_eq_of _ _ _ _ fun t t' hJ ht ht' => ?_
  have key : ∀ c, c ∈ leftCuts X ∪ rightCuts X → t c = t' c := by
    intro c hc
    by_cases hi : c ∈ interiorCuts X
    · exact hJ c hi
    · rw [ht c hi, ht' c hi]
      apply h
      simp only [boundaryCuts, interiorCuts, Finset.mem_union, Finset.mem_inter,
        Finset.mem_sdiff] at hc hi ⊢
      tauto
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [key i.castSucc (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)),
    key i.succ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))]

theorem sumOver_empty (s : CutStates w W) (F : Table w W) : sumOver ∅ s F = F s := by
  unfold sumOver
  rw [Finset.sum_eq_single s]
  · rw [if_pos fun _ _ => rfl]
  · intro t _ ht
    rw [if_neg]
    intro h
    exact ht (funext fun c => h c (Finset.notMem_empty c))
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem singleTable_eq (M : Fin w → Matrix (Fin W) (Fin W) (ZMod 2)) (i : Fin w) :
    singleTable M i = trueTable M {i} := by
  funext s
  have h0 : interiorCuts ({i} : Finset (Fin w)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    simp only [interiorCuts, leftCuts, rightCuts, Finset.image_singleton, Finset.mem_inter,
      Finset.mem_singleton] at hc
    exact absurd (hc.1.symm.trans hc.2) (Fin.castSucc_lt_succ (i := i)).ne
  simp only [trueTable, h0, sumOver_empty, singleTable, Finset.prod_singleton]

theorem mod_cases {N a : ℕ} (ha : a < 2 * N) : a % N < N ∧ (a % N = a ∨ a % N + N = a) := by
  have hN : 0 < N := by omega
  refine ⟨Nat.mod_lt _ hN, ?_⟩
  by_cases h : a < N
  · left
    exact Nat.mod_eq_of_lt h
  · right
    obtain ⟨b, rfl⟩ : ∃ b, a = b + N := ⟨a - N, by omega⟩
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem mod_eq' {N a m : ℕ} (hm : m < N) (h : a = m ∨ a = m + N) : a % N = m := by
  rcases h with rfl | rfl
  · exact Nat.mod_eq_of_lt hm
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hm]

theorem mem_childArc (σ : ℕ → Fin w) (N k j : ℕ) (x : Fin w) :
    x ∈ childArc σ N k j ↔ ∃ i, i < k ∧ σ ((j + 1 + i) % N) = x := by
  simp only [childArc, Finset.mem_image, Finset.mem_range]

theorem childArc_mod (σ : ℕ → Fin w) (N k j : ℕ) :
    childArc σ N k (j % N) = childArc σ N k j := by
  have h : ∀ i, (j % N + 1 + i) % N = (j + 1 + i) % N := by
    intro i
    rw [add_assoc, add_assoc, Nat.mod_add_mod]
  simp only [childArc, h]

theorem arc_facts (σ : ℕ → Fin w) (k : ℕ) (X : Finset (Fin w))
    (hσ : Set.BijOn σ (Finset.range (2 * k + 1)) X) (q : ℕ) (hq : q < 2 * k + 1) :
    Disjoint (childArc σ (2 * k + 1) k q) {σ q} ∧
      Disjoint (childArc σ (2 * k + 1) k q ∪ {σ q}) (childArc σ (2 * k + 1) k (q + k)) ∧
      childArc σ (2 * k + 1) k q ∪ {σ q} ∪ childArc σ (2 * k + 1) k (q + k) = X := by
  have hinj : ∀ a b, a < 2 * k + 1 → b < 2 * k + 1 → σ a = σ b → a = b := fun a b ha hb h =>
    hσ.injOn (Finset.mem_coe.2 (Finset.mem_range.2 ha)) (Finset.mem_coe.2 (Finset.mem_range.2 hb)) h
  have hmaps : ∀ a, a < 2 * k + 1 → σ a ∈ X := fun a ha =>
    Finset.mem_coe.1 (hσ.mapsTo (Finset.mem_coe.2 (Finset.mem_range.2 ha)))
  have hsurj : ∀ x ∈ X, ∃ m, m < 2 * k + 1 ∧ σ m = x := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := hσ.surjOn (Finset.mem_coe.2 hx)
    exact ⟨m, Finset.mem_range.1 (Finset.mem_coe.1 hm), rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_singleton_right, mem_childArc]
    rintro ⟨i, hi, h⟩
    obtain ⟨h1, h2⟩ := mod_cases (N := 2 * k + 1) (a := q + 1 + i) (by omega)
    have := hinj _ _ h1 hq h
    omega
  · rw [Finset.disjoint_union_left]
    constructor
    · rw [Finset.disjoint_left]
      intro x hx hx'
      rw [mem_childArc] at hx hx'
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨i', hi', h⟩ := hx'
      obtain ⟨h1, h2⟩ := mod_cases (N := 2 * k + 1) (a := q + 1 + i) (by omega)
      obtain ⟨h1', h2'⟩ := mod_cases (N := 2 * k + 1) (a := q + k + 1 + i') (by omega)
      have := hinj _ _ h1' h1 h
      omega
    · rw [Finset.disjoint_singleton_left, mem_childArc]
      rintro ⟨i, hi, h⟩
      obtain ⟨h1, h2⟩ := mod_cases (N := 2 * k + 1) (a := q + k + 1 + i) (by omega)
      have := hinj _ _ h1 hq h
      omega
  · ext x
    simp only [Finset.mem_union, Finset.mem_singleton, mem_childArc]
    constructor
    · rintro ((⟨i, hi, rfl⟩ | rfl) | ⟨i, hi, rfl⟩)
      · exact hmaps _ (Nat.mod_lt _ (by omega))
      · exact hmaps _ hq
      · exact hmaps _ (Nat.mod_lt _ (by omega))
    · intro hx
      obtain ⟨m, hm, rfl⟩ := hsurj x hx
      by_cases h0 : m = q
      · exact Or.inl (Or.inr (by rw [h0]))
      by_cases h1 : q < m
      · by_cases h2 : m ≤ q + k
        · exact Or.inl (Or.inl ⟨m - q - 1, by omega,
            by rw [mod_eq' hm (Or.inl (by omega))]⟩)
        · exact Or.inr ⟨m - q - k - 1, by omega,
            by rw [mod_eq' hm (Or.inl (by omega))]⟩
      · by_cases h2 : m + (2 * k + 1) ≤ q + k
        · exact Or.inl (Or.inl ⟨m + (2 * k + 1) - q - 1, by omega,
            by rw [mod_eq' hm (Or.inr (by omega))]⟩)
        · exact Or.inr ⟨m + (2 * k + 1) - q - k - 1, by omega,
            by rw [mod_eq' hm (Or.inr (by omega))]⟩

theorem livesOn_glue (A B : Finset (Fin w)) (P Q : Table w W) (hP : LivesOn P A)
    (hQ : LivesOn Q B) : LivesOn (glue A B P Q) (A ∪ B) := by
  intro s s' h
  unfold glue
  refine sumOver_eq_of _ _ _ _ fun t t' hJ ht ht' => ?_
  have key : ∀ c, c ∈ boundaryCuts A ∨ c ∈ boundaryCuts B → t c = t' c := by
    intro c hc
    by_cases hj : c ∈ junctionCuts A B
    · exact hJ c hj
    · rw [ht c hj, ht' c hj]
      apply h
      have hl : leftCuts (A ∪ B) = leftCuts A ∪ leftCuts B := Finset.image_union _ _
      have hr : rightCuts (A ∪ B) = rightCuts A ∪ rightCuts B := Finset.image_union _ _
      simp only [boundaryCuts, junctionCuts, hl, hr, Finset.mem_union, Finset.mem_inter,
        Finset.mem_sdiff] at hc hj ⊢
      tauto
  show P t * Q t = P t' * Q t'
  rw [hP t t' (fun c hc => key c (Or.inl hc)), hQ t t' (fun c hc => key c (Or.inr hc))]

theorem livesOn_add {P Q : Table w W} {X : Finset (Fin w)} (hP : LivesOn P X)
    (hQ : LivesOn Q X) : LivesOn (P + Q) X := by
  intro s s' h
  show P s + Q s = P s' + Q s'
  rw [hP s s' h, hQ s s' h]

theorem livesOn_zero (X : Finset (Fin w)) : LivesOn (0 : Table w W) X := fun _ _ _ => rfl

theorem livesOn_pivotOp (M : Fin w → Matrix (Fin W) (Fin W) (ZMod 2)) (X : Finset (Fin w))
    (k : ℕ) (σ : ℕ → Fin w) (hσ : Set.BijOn σ (Finset.range (2 * k + 1)) X)
    (Y : Finset (Fin w) → Table w W) (hY : ∀ B, LivesOn (Y B) B) :
    LivesOn (pivotOp M σ k Y) X := by
  intro s s' h
  unfold pivotOp
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨_, _, hU⟩ := arc_facts σ k X hσ q (Finset.mem_range.1 hq)
  have hs : LivesOn (singleTable M (σ q)) {σ q} := by
    rw [singleTable_eq]
    exact livesOn_trueTable M _
  have hl := livesOn_glue _ _ _ _
    (livesOn_glue _ _ _ _ (hY (childArc σ (2 * k + 1) k q)) hs)
    (hY (childArc σ (2 * k + 1) k (q + k)))
  rw [hU] at hl
  exact hl s s' h

section levels

variable {V : Type*} [AddCommGroup V]

theorem singleTable_aff (Mh : V → Fin w → Matrix (Fin W) (Fin W) (ZMod 2))
    (hMh : ∀ (i : Fin w) (r v : V), Mh v i = Mh 0 i + Mh r i + Mh (r + v) i)
    (i : Fin w) (r v : V) :
    singleTable (Mh v) i =
      singleTable (Mh 0) i + singleTable (Mh r) i + singleTable (Mh (r + v)) i := by
  funext s
  exact congrFun (congrFun (hMh i r v) (s i.castSucc)) (s i.succ)

theorem pivotOp_aff (Mh : V → Fin w → Matrix (Fin W) (Fin W) (ZMod 2))
    (hMh : ∀ (i : Fin w) (r v : V), Mh v i = Mh 0 i + Mh r i + Mh (r + v) i)
    (σ : ℕ → Fin w) (k : ℕ) (Y : Finset (Fin w) → Table w W) (r v : V) :
    pivotOp (Mh v) σ k Y =
      pivotOp (Mh 0) σ k Y + pivotOp (Mh r) σ k Y + pivotOp (Mh (r + v)) σ k Y := by
  have e : ∀ (A B A' B' : Finset (Fin w)) (P Q : Table w W) (x : Fin w),
      glue A B (glue A' B' P (singleTable (Mh v) x)) Q =
        glue A B (glue A' B' P (singleTable (Mh 0) x)) Q +
          glue A B (glue A' B' P (singleTable (Mh r) x)) Q +
          glue A B (glue A' B' P (singleTable (Mh (r + v)) x)) Q := by
    intro A B A' B' P Q x
    rw [singleTable_aff Mh hMh x r v, (glue_bilinear A' B' P P _ _).2,
      (glue_bilinear A' B' P P _ _).2, (glue_bilinear A B _ _ Q Q).1,
      (glue_bilinear A B _ _ Q Q).1]
  funext s
  simp only [pivotOp, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact congrFun (e _ _ _ _ _ _ _) s

variable (Mh : V → Fin w → Matrix (Fin W) (Fin W) (ZMod 2)) (ord : Finset (Fin w) → ℕ → Fin w)

omit [AddCommGroup V] in
theorem levelOp_pos1 {X : Finset (Fin w)} (hX : InLevel 1 X) (Y : Finset (Fin w) → Table w W)
    (v : V) : levelOp Mh ord 1 Y v X = trueTable (Mh v) X := by
  simp only [levelOp, if_pos hX, if_true]

omit [AddCommGroup V] in
theorem levelOp_pos2 {j : ℕ} {X : Finset (Fin w)} (hX : InLevel j X) (hj : j ≠ 1)
    (Y : Finset (Fin w) → Table w W) (v : V) :
    levelOp Mh ord j Y v X = pivotOp (Mh v) (ord X) (2 ^ (j - 1) - 1) Y := by
  simp only [levelOp, if_pos hX, if_neg hj]

omit [AddCommGroup V] in
theorem levelOp_neg {j : ℕ} {X : Finset (Fin w)} (hX : ¬ InLevel j X)
    (Y : Finset (Fin w) → Table w W) (v : V) : levelOp Mh ord j Y v X = 0 := by
  simp only [levelOp, if_neg hX]

omit [AddCommGroup V] in
theorem levelTrue_pos {j : ℕ} {X : Finset (Fin w)} (hX : InLevel j X) (v : V) :
    levelTrue Mh j v X = trueTable (Mh v) X := by
  simp only [levelTrue, if_pos hX]

omit [AddCommGroup V] in
theorem levelTrue_neg {j : ℕ} {X : Finset (Fin w)} (hX : ¬ InLevel j X) (v : V) :
    levelTrue Mh j v X = 0 := by
  simp only [levelTrue, if_neg hX]

omit [AddCommGroup V] in
theorem livesOn_levelTrue (j : ℕ) (v : V) (X : Finset (Fin w)) :
    LivesOn (levelTrue Mh j v X) X := by
  by_cases hX : InLevel j X
  · rw [levelTrue_pos Mh hX]
    exact livesOn_trueTable _ _
  · rw [levelTrue_neg Mh hX]
    exact livesOn_zero X

theorem level_data {ord : Finset (Fin w) → ℕ → Fin w} (hord : IsBalancedSystem ord) (j' : ℕ)
    (X : Finset (Fin w)) (hX : InLevel (j' + 2) X) :
    1 ≤ 2 ^ (j' + 1) - 1 ∧ X.card = 2 * (2 ^ (j' + 1) - 1) + 1 ∧
      Set.BijOn (ord X) (Finset.range (2 * (2 ^ (j' + 1) - 1) + 1)) X ∧
      ∀ q, InLevel (j' + 1)
        (childArc (ord X) (2 * (2 ^ (j' + 1) - 1) + 1) (2 ^ (j' + 1) - 1) q) := by
  obtain ⟨hb, ha⟩ := hord j' X hX
  have hp : 2 ^ (j' + 2) = 2 * 2 ^ (j' + 1) := by
    rw [pow_succ 2 (j' + 1)]
    ring
  have hp1 : 2 ^ 1 ≤ 2 ^ (j' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc : X.card = 2 * (2 ^ (j' + 1) - 1) + 1 := by
    have := hX.1
    omega
  rw [hc] at hb ha
  exact ⟨by omega, hc, hb, ha⟩

omit [AddCommGroup V] in
theorem levelOp_base (Y : Finset (Fin w) → Table w W) (v : V) :
    levelOp Mh ord 1 Y v = levelTrue Mh 1 v := by
  funext X
  by_cases hX : InLevel 1 X
  · rw [levelOp_pos1 Mh ord hX, levelTrue_pos Mh hX]
  · rw [levelOp_neg Mh ord hX, levelTrue_neg Mh hX]

theorem levelOp_aff
    (hMh : ∀ (i : Fin w) (r v : V), Mh v i = Mh 0 i + Mh r i + Mh (r + v) i)
    (j : ℕ) (Y : Finset (Fin w) → Table w W) (r v : V) :
    levelOp Mh ord j Y v =
      levelOp Mh ord j Y 0 + levelOp Mh ord j Y r + levelOp Mh ord j Y (r + v) := by
  funext X
  rw [Pi.add_apply, Pi.add_apply]
  by_cases hX : InLevel j X
  · by_cases hj : j = 1
    · subst hj
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hX.1
      rw [levelOp_pos1 Mh ord hX, levelOp_pos1 Mh ord hX, levelOp_pos1 Mh ord hX,
        levelOp_pos1 Mh ord hX, ← singleTable_eq, ← singleTable_eq, ← singleTable_eq,
        ← singleTable_eq]
      exact singleTable_aff Mh hMh i r v
    · rw [levelOp_pos2 Mh ord hX hj, levelOp_pos2 Mh ord hX hj, levelOp_pos2 Mh ord hX hj,
        levelOp_pos2 Mh ord hX hj]
      exact pivotOp_aff Mh hMh _ _ Y r v
  · rw [levelOp_neg Mh ord hX, levelOp_neg Mh ord hX, levelOp_neg Mh ord hX,
      levelOp_neg Mh ord hX, add_zero, add_zero]

omit [AddCommGroup V] in
theorem levelOp_pivot (hord : IsBalancedSystem ord) (j : ℕ) (hj : 2 ≤ j)
    (Y : Finset (Fin w) → Table w W) (hY : ∀ B, LivesOn (Y B) B) (v : V) :
    levelOp Mh ord j Y v + levelOp Mh ord j (Y + levelTrue Mh (j - 1) v) v =
      levelTrue Mh j v := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
  funext X
  rw [Pi.add_apply]
  by_cases hX : InLevel (j' + 2) X
  · obtain ⟨hk, hcard, hσ, harc⟩ := level_data hord j' X hX
    have e1 : j' + 2 - 1 = j' + 1 := rfl
    rw [levelOp_pos2 Mh ord hX (by omega), levelOp_pos2 Mh ord hX (by omega),
      levelTrue_pos Mh hX, e1]
    have e2 : pivotOp (Mh v) (ord X) (2 ^ (j' + 1) - 1) (Y + levelTrue Mh (j' + 1) v) =
        pivotOp (Mh v) (ord X) (2 ^ (j' + 1) - 1) (fun B => Y B + trueTable (Mh v) B) := by
      funext s
      unfold pivotOp
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Pi.add_apply, levelTrue_pos Mh (harc q),
        levelTrue_pos Mh (harc (q + (2 ^ (j' + 1) - 1)))]
    rw [e2]
    exact (pivot_identity (Mh v) X _ hk hcard (ord X) hσ Y hY).symm
  · rw [levelOp_neg Mh ord hX, levelOp_neg Mh ord hX, levelTrue_neg Mh hX, add_zero]

omit [AddCommGroup V] in
theorem livesOn_levelOp (hord : IsBalancedSystem ord) (j : ℕ) (hj : 1 ≤ j)
    (Y : Finset (Fin w) → Table w W) (hY : ∀ B, LivesOn (Y B) B) (v : V)
    (X : Finset (Fin w)) : LivesOn (levelOp Mh ord j Y v X) X := by
  by_cases hX : InLevel j X
  · by_cases h1 : j = 1
    · subst h1
      rw [levelOp_pos1 Mh ord hX]
      exact livesOn_trueTable _ _
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
      obtain ⟨hk, hcard, hσ, harc⟩ := level_data hord j' X hX
      rw [levelOp_pos2 Mh ord hX h1]
      exact livesOn_pivotOp _ X _ _ hσ Y hY
  · rw [levelOp_neg Mh ord hX]
    exact livesOn_zero X

/-- Projection of a mask onto the masks living on their index sets: evaluate after
resetting every non-boundary cut to the fixed state `c0`. -/
def proj (c0 : Fin W) (Y : Finset (Fin w) → Table w W) : Finset (Fin w) → Table w W :=
  fun B s => Y B (fun c => if c ∈ boundaryCuts B then s c else c0)

theorem proj_lives (c0 : Fin W) (Y : Finset (Fin w) → Table w W) (B : Finset (Fin w)) :
    LivesOn (proj c0 Y B) B := by
  intro s s' h
  have e : (fun c => if c ∈ boundaryCuts B then s c else c0) =
      (fun c => if c ∈ boundaryCuts B then s' c else c0) := by
    funext c
    by_cases hc : c ∈ boundaryCuts B
    · simp only [hc, if_true]
      exact h c hc
    · simp only [hc, if_false]
  show Y B _ = Y B _
  rw [e]

theorem proj_of_lives (c0 : Fin W) (Y : Finset (Fin w) → Table w W)
    (hY : ∀ B, LivesOn (Y B) B) : proj c0 Y = Y := by
  funext B s
  exact hY B _ _ (fun c hc => by simp only [hc, if_true])

theorem proj_add (c0 : Fin W) (Y Y' : Finset (Fin w) → Table w W) :
    proj c0 (Y + Y') = proj c0 Y + proj c0 Y' := rfl

omit [AddCommGroup V] in
theorem runLevels_cons {β : Type*} [AddCommGroup V] [AddCommGroup β] (A : ℕ → β → V → β) (h : V)
    (j : ℕ) (l : List ℕ) (s : SchedState V β) :
    runLevels A h (j :: l) s = runLevels A h l (schedStep A h j s) := rfl

omit [AddCommGroup V] in
theorem runLevels_nil {β : Type*} [AddCommGroup V] [AddCommGroup β] (A : ℕ → β → V → β) (h : V)
    (s : SchedState V β) : runLevels A h [] s = s := rfl

theorem run_eq (hord : IsBalancedSystem ord) (c0 : Fin W) (h : V) :
    ∀ (L : List ℕ), (∀ j ∈ L, 1 ≤ j) →
      ∀ s : SchedState V (Finset (Fin w) → Table w W),
        (∀ (j : ℕ) (B : Finset (Fin w)), LivesOn (s.bank j B) B) →
        runLevels (fun j Y v => levelOp Mh ord j (proj c0 Y) v) h L s =
          runLevels (levelOp Mh ord) h L s := by
  intro L
  induction L with
  | nil =>
    intro _ s _
    exact (runLevels_nil _ _ _).trans (runLevels_nil _ _ _).symm
  | cons j L ih =>
    intro hL s hs
    have hj : 1 ≤ j := hL j List.mem_cons_self
    have e : proj c0 (s.bank (j - 1)) = s.bank (j - 1) := proj_of_lives c0 _ (hs (j - 1))
    have hstep : schedStep (fun j Y v => levelOp Mh ord j (proj c0 Y) v) h j s =
        schedStep (levelOp Mh ord) h j s := by
      simp only [schedStep, e]
    rw [runLevels_cons, runLevels_cons, hstep]
    refine ih (fun i hi => hL i (List.mem_cons_of_mem _ hi)) _ ?_
    intro i B
    have lv : ∀ x : V, LivesOn (levelOp Mh ord j (s.bank (j - 1)) x B) B := fun x =>
      livesOn_levelOp Mh ord hord j hj _ (hs (j - 1)) x B
    by_cases hi : i = j
    · subst hi
      simp only [schedStep, Function.update_self, Pi.add_apply]
      exact livesOn_add (livesOn_add (hs i B) (livesOn_add (lv 0) (lv s.buf))) (lv (s.buf + h))
    · simp only [schedStep, Function.update_of_ne hi]
      exact hs i B

theorem mem_fullSchedule {d j : ℕ} (hj : j ∈ fullSchedule d) : 1 ≤ j := by
  simp only [fullSchedule, passLevels, List.mem_append, List.mem_map, List.mem_range] at hj
  rcases hj with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> omega

end levels

end CatalyticNC2.Sol_word_translator

open CatalyticNC2.Sol_word_translator in
theorem solution {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {w W d : ℕ}
    (hd : 2 ≤ d) (hw : w = 2 ^ d - 1)
    (Mh : V → Fin w → Matrix (Fin W) (Fin W) (ZMod 2))
    (hMh : ∀ (i : Fin w) (r v : V), Mh v i = Mh 0 i + Mh r i + Mh (r + v) i)
    (ord : Finset (Fin w) → ℕ → Fin w) (hord : IsBalancedSystem ord)
    (h : V) (s : SchedState V (Finset (Fin w) → Table w W))
    (hs : ∀ (j : ℕ) (B : Finset (Fin w)), LivesOn (s.bank j B) B) :
    (runLevels (levelOp Mh ord) h (fullSchedule d) s).buf = s.buf ∧
      (∀ j, j ≠ d →
        (runLevels (levelOp Mh ord) h (fullSchedule d) s).bank j = s.bank j) ∧
      (runLevels (levelOp Mh ord) h (fullSchedule d) s).bank d =
        s.bank d + levelTrue Mh d h := by
  rcases Nat.eq_zero_or_pos W with hW | hW
  · subst hW
    have : IsEmpty (CutStates w 0) := ⟨fun t => (t 0).elim0⟩
    have : Subsingleton (Finset (Fin w) → Table w 0) := inferInstance
    obtain ⟨h1, h2, h3, -⟩ := schedule_restores (levelOp Mh ord) (levelTrue Mh) d hd
      (fun _ _ => Subsingleton.elim _ _) (fun _ _ _ _ => Subsingleton.elim _ _)
      (fun _ _ _ _ => Subsingleton.elim _ _) h s
    exact ⟨h1, h2, h3⟩
  · have key := schedule_restores
      (fun j Y v => levelOp Mh ord j (proj (⟨0, hW⟩ : Fin W) Y) v) (levelTrue Mh) d hd
      (fun Y v => levelOp_base Mh ord _ v)
      (fun j Y r v => levelOp_aff Mh ord hMh j _ r v)
      (fun j hj Y v => by
        have hp := levelOp_pivot Mh ord hord j hj (proj (⟨0, hW⟩ : Fin W) Y)
          (proj_lives _ Y) v
        have e : proj (⟨0, hW⟩ : Fin W) (Y + levelTrue Mh (j - 1) v) =
            proj (⟨0, hW⟩ : Fin W) Y + levelTrue Mh (j - 1) v := by
          rw [proj_add, proj_of_lives _ (levelTrue Mh (j - 1) v)
            (fun B => livesOn_levelTrue Mh (j - 1) v B)]
        show levelOp Mh ord j (proj (⟨0, hW⟩ : Fin W) Y) v +
          levelOp Mh ord j (proj (⟨0, hW⟩ : Fin W) (Y + levelTrue Mh (j - 1) v)) v =
            levelTrue Mh j v
        rw [e]
        exact hp)
      h s
    rw [run_eq Mh ord hord ⟨0, hW⟩ h (fullSchedule d) (fun j hj => mem_fullSchedule hj) s hs]
      at key
    exact ⟨key.1, key.2.1, key.2.2.1⟩
