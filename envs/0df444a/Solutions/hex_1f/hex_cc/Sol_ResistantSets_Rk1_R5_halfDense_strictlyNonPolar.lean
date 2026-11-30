-- Prove2me | solution 1 for ResistantSets.Rk1_R5_halfDense_strictlyNonPolar
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T17:22:17.522385+00:00
-- url     : https://prove2.me/submissions/08c3a6ee-c2a6-4fa5-8d04-4d1ae6761602

import Mathlib
import Definitions.hex_25.hex_74.Def_ResistantSets_IsHalfDense
import Definitions.hex_18.hex_c0.Def_ResistantSets_twist
import Definitions.hex_74.hex_96.Def_ResistantSets_IsStrictlyNonPolar
import Definitions.hex_3c.hex_81.Def_ResistantSets_Rk1
import Definitions.hex_0f.hex_42.Def_ResistantSets_R5

namespace ResistantSets.Common
open ResistantSets

@[simp] theorem rs_cmpl_apply {n : ℕ} (x : Fin n → Bool) (j : Fin n) : cmpl x j = !x j := rfl

/-- Membership in `S₁ ∗ {0}`. -/
theorem rs_mem_reflProd_zero {m : ℕ} (S₁ : Finset (Fin m → Bool)) (z : Fin (m + 1) → Bool) :
    z ∈ reflProd (n₂ := 1) S₁ {fun _ => false} ↔ (Fin.init z ∈ S₁ ↔ z (Fin.last m) = false) := by
  unfold reflProd
  have hl : (fun j : Fin 1 => z (Fin.natAdd m j)) ∈ ({fun _ => false} : Finset (Fin 1 → Bool)) ↔
      z (Fin.last m) = false := by
    rw [Finset.mem_singleton]
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext j; rw [Subsingleton.elim j 0]; exact h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hl]
  change ((Fin.init z ∈ S₁ ∧ _) ∨ (Fin.init z ∉ S₁ ∧ ¬ _)) ↔ _
  tauto

theorem rs_snoc_mem_reflProd_zero {m : ℕ} (S₁ : Finset (Fin m → Bool)) (x : Fin m → Bool)
    (b : Bool) :
    (Fin.snoc x b : Fin (m + 1) → Bool) ∈ reflProd (n₂ := 1) S₁ {fun _ => false} ↔
      (x ∈ S₁ ↔ b = false) := by
  rw [rs_mem_reflProd_zero, Fin.init_snoc, Fin.snoc_last]

/-- `S₁ ∗ {0}` has `2ᵐ` points: each `x` has exactly one last bit (first proved in
Rk1_R5_halfDense_strictlyNonPolar). -/
theorem rs_card_reflProd_zero {m : ℕ} (S₁ : Finset (Fin m → Bool)) :
    (reflProd (n₂ := 1) S₁ {fun _ => false}).card = 2 ^ m := by
  have h : (reflProd (n₂ := 1) S₁ {fun _ => false}).card =
      (Finset.univ : Finset (Fin m → Bool)).card := by
    refine Finset.card_bij' (fun z _ => Fin.init z)
      (fun x _ => (Fin.snoc x (decide (x ∉ S₁)) : Fin (m + 1) → Bool)) ?_ ?_ ?_ ?_
    · intros; exact Finset.mem_univ _
    · intro x _
      rw [rs_snoc_mem_reflProd_zero]
      by_cases hx : x ∈ S₁ <;> simp [hx]
    · intro z hz
      rw [rs_mem_reflProd_zero] at hz
      conv_rhs => rw [← Fin.snoc_init_self z]
      congr 1
      by_cases hx : Fin.init z ∈ S₁
      · simp [hx, hz.1 hx]
      · have : z (Fin.last m) = true := by
          cases h : z (Fin.last m)
          · exact absurd (hz.2 h) hx
          · rfl
        simp [hx, this]
    · intro x _; exact Fin.init_snoc _ _
  rw [h, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

theorem rs_halfDense_reflProd_zero {m : ℕ} (S₁ : Finset (Fin m → Bool)) :
    IsHalfDense (reflProd (n₂ := 1) S₁ {fun _ => false}) := by
  unfold IsHalfDense
  rw [rs_card_reflProd_zero, pow_succ]; ring

/-- `S₁ ∗ {0}` is non-polar when `S₁` is closed under complement and contains `0`, `1` and
misses some point (first proved in Rk1_R5_halfDense_strictlyNonPolar). -/
theorem rs_reflProd_zero_nonpolar {m : ℕ} (S₁ : Finset (Fin m → Bool))
    (hc : ∀ x, cmpl x ∈ S₁ ↔ x ∈ S₁) (h0 : (fun _ => false) ∈ S₁) (h1 : (fun _ => true) ∈ S₁)
    (hx : ∃ x, x ∉ S₁) : ¬ IsPolar (reflProd (n₂ := 1) S₁ {fun _ => false}) := by
  rintro (⟨a, ha, b, hb, hab⟩ | ⟨i, hi⟩)
  · rw [rs_mem_reflProd_zero] at ha hb
    have hinit : Fin.init b = cmpl (Fin.init a) := by
      funext j; have := hab j.castSucc
      simp only [Fin.init, rs_cmpl_apply]
      cases h : a j.castSucc <;> cases h' : b j.castSucc <;> simp_all
    have hl : b (Fin.last m) = !a (Fin.last m) := by
      have := hab (Fin.last m)
      cases h : a (Fin.last m) <;> cases h' : b (Fin.last m) <;> simp_all
    rw [hinit, hc, hl] at hb
    cases h : a (Fin.last m) <;> simp_all
  · obtain ⟨x, hx⟩ := hx
    induction i using Fin.lastCases with
    | last =>
      have := hi (Fin.snoc (fun _ => false) false)
        ((rs_snoc_mem_reflProd_zero S₁ (fun _ => false) false).2 (by simp [h0]))
        (Fin.snoc x true) ((rs_snoc_mem_reflProd_zero S₁ x true).2 (by simp [hx]))
      rw [Fin.snoc_last, Fin.snoc_last] at this
      exact Bool.false_ne_true this
    | cast i =>
      have := hi (Fin.snoc (fun _ => false) false)
        ((rs_snoc_mem_reflProd_zero S₁ (fun _ => false) false).2 (by simp [h0]))
        (Fin.snoc (fun _ => true) false)
        ((rs_snoc_mem_reflProd_zero S₁ (fun _ => true) false).2 (by simp [h1]))
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at this
      exact Bool.false_ne_true this

/-- Polarity of a restriction, read off on `S`: the kept coordinates are `K`, the fixed ones
take the values of `a` (first proved in Rk1_R5_halfDense_strictlyNonPolar). -/
def PolarAt {n : ℕ} (S : Finset (Fin n → Bool)) (K a : Fin n → Bool) : Prop :=
  (∃ x ∈ S, ∃ y ∈ S, (∀ j, K j = false → x j = a j ∧ y j = a j) ∧ ∀ j, K j = true → x j ≠ y j) ∨
  ∃ c, K c = true ∧ ∀ x ∈ S, ∀ y ∈ S, (∀ j, K j = false → x j = a j ∧ y j = a j) → x c = y c

theorem rs_polar_restrict_of {n m : ℕ} (S : Finset (Fin n → Bool)) (ι : Fin m ↪ Fin n)
    (a : Fin n → Bool) (h : PolarAt S (fun j => decide (∃ k, ι k = j)) a) :
    IsPolar (restrict S ι a) := by
  have hoff : ∀ j, (∀ k, ι k ≠ j) ↔ decide (∃ k, ι k = j) = false := by
    intro j; simp
  rcases h with ⟨x, hx, y, hy, hag, hxy⟩ | ⟨c, hc, hall⟩
  · left
    refine ⟨fun k => x (ι k), ?_, fun k => y (ι k), ?_, fun k => hxy (ι k) (by simp)⟩
    · simp only [restrict, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x, hx, fun _ => rfl, fun j hj => (hag j ((hoff j).1 hj)).1⟩
    · simp only [restrict, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨y, hy, fun _ => rfl, fun j hj => (hag j ((hoff j).1 hj)).2⟩
  · right
    obtain ⟨k0, rfl⟩ : ∃ k, ι k = c := by simpa using hc
    refine ⟨k0, fun p hp q hq => ?_⟩
    simp only [restrict, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    obtain ⟨x, hx, hxp, hxa⟩ := hp
    obtain ⟨y, hy, hyq, hya⟩ := hq
    rw [← hxp, ← hyq]
    exact hall x hx y hy fun j hj => ⟨hxa j ((hoff j).2 hj), hya j ((hoff j).2 hj)⟩

/-- If two kept points of `S` that differ at `c₀` differ at every kept coordinate, the
restriction is polar. -/
theorem rs_polarAt_of_split {n : ℕ} (S : Finset (Fin n → Bool)) (K a : Fin n → Bool) (c₀ : Fin n)
    (hc₀ : K c₀ = true)
    (h : ∀ x ∈ S, ∀ y ∈ S, (∀ j, K j = false → x j = a j ∧ y j = a j) → x c₀ ≠ y c₀ →
      ∀ j, K j = true → x j ≠ y j) : PolarAt S K a := by
  by_cases hall : ∀ x ∈ S, ∀ y ∈ S, (∀ j, K j = false → x j = a j ∧ y j = a j) → x c₀ = y c₀
  · exact Or.inr ⟨c₀, hc₀, hall⟩
  · push_neg at hall
    obtain ⟨x, hx, y, hy, hag, hne⟩ := hall
    exact Or.inl ⟨x, hx, y, hy, hag, h x hx y hy hag hne⟩

/-! ### `R_{k,1}` -/

theorem rs_mem_Rk1 (k : ℕ) (z : Fin (k + 2) → Bool) :
    z ∈ Rk1 k ↔ ((∀ i j : Fin (k + 2), i ≠ Fin.last (k + 1) → j ≠ Fin.last (k + 1) → z i = z j) ↔
      z (Fin.last (k + 1)) = false) := by
  unfold Rk1
  rw [rs_mem_reflProd_zero (m := k + 1)]
  apply iff_congr _ Iff.rfl
  have h0 : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := by
    intro h; have := congrArg Fin.val h; simp at this
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h) i j hi hj
    all_goals
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 hi
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hj
      have h1 := congrFun h i'; have h2 := congrFun h j'
      simp only [Fin.init] at h1 h2
      rw [h1, h2]
  · intro h
    have key : ∀ i : Fin (k + 1), Fin.init z i = z 0 := fun i =>
      h _ _ (Fin.castSucc_lt_last i).ne h0
    cases hz : z 0
    · left; funext i; rw [key, hz]
    · right; funext i; rw [key, hz]

theorem rs_Rk1_polarAt (k : ℕ) (hk : 1 ≤ k) (K a : Fin (k + 2) → Bool)
    (hKf : ∃ j, K j = false) (hKt : ∃ j, K j = true) : PolarAt (Rk1 k) K a := by
  set L := Fin.last (k + 1) with hLdef
  by_cases hKL : K L = false
  · obtain ⟨c₀, hc₀⟩ := hKt
    have hc₀L : c₀ ≠ L := by rintro rfl; simp [hKL] at hc₀
    by_cases haL : a L = false
    · refine rs_polarAt_of_split _ K a c₀ hc₀ fun x hx y hy hag hne j hj => ?_
      have hjL : j ≠ L := by rintro rfl; simp [hKL] at hj
      rw [rs_mem_Rk1] at hx hy
      have hxc := hx.2 ((hag L hKL).1.trans haL)
      have hyc := hy.2 ((hag L hKL).2.trans haL)
      rw [hxc _ _ hjL hc₀L, hyc _ _ hjL hc₀L]; exact hne
    · have haL' : a L = true := by simpa using haL
      by_cases hc₁ : ∃ c₁, K c₁ = true ∧ c₁ ≠ c₀
      · obtain ⟨c₁, hc₁, hc₁₀⟩ := hc₁
        have hc₁L : c₁ ≠ L := by rintro rfl; simp [hKL] at hc₁
        left
        refine ⟨fun j => if K j = true then decide (j = c₀) else a j, ?_,
          fun j => if K j = true then !decide (j = c₀) else a j, ?_, ?_, ?_⟩
        · rw [rs_mem_Rk1, ← hLdef]
          simp only [hKL, haL', Bool.false_eq_true, Bool.true_eq_false, if_false, iff_false, not_forall]
          exact ⟨c₀, c₁, hc₀L, hc₁L, by simp [hc₀, hc₁, hc₁₀]⟩
        · rw [rs_mem_Rk1, ← hLdef]
          simp only [hKL, haL', Bool.false_eq_true, Bool.true_eq_false, if_false, iff_false, not_forall]
          exact ⟨c₀, c₁, hc₀L, hc₁L, by simp [hc₀, hc₁, hc₁₀]⟩
        · intro j hj; simp [hj]
        · intro j hj; simp [hj]
      · push_neg at hc₁
        exact rs_polarAt_of_split _ K a c₀ hc₀ fun x _ y _ _ hne j hj => by
          rw [hc₁ j hj]; exact hne
  · have hKL' : K L = true := by simpa using hKL
    obtain ⟨j₀, hj₀⟩ := hKf
    have hj₀L : j₀ ≠ L := by rintro rfl; simp [hKL'] at hj₀
    -- a kept point with last bit `0` is constant off `L`, so equal to `a j₀` there
    have hlow : ∀ x ∈ Rk1 k, (∀ j, K j = false → x j = a j) → x L = false →
        ∀ j, j ≠ L → x j = a j₀ := by
      intro x hx hag hxL j hj
      rw [rs_mem_Rk1] at hx
      rw [hx.2 hxL j j₀ hj hj₀L, hag j₀ hj₀]
    by_cases hconst : (∃ c₁, K c₁ = true ∧ c₁ ≠ L) ∧ ∀ j, K j = false → a j = a j₀
    · obtain ⟨⟨c₁, hc₁, hc₁L⟩, hac⟩ := hconst
      left
      refine ⟨fun j => if j = L then false else a j₀, ?_,
        fun j => if K j = true then (if j = L then true else !a j₀) else a j, ?_, ?_, ?_⟩
      · rw [rs_mem_Rk1, ← hLdef]
        simp only [if_true, iff_true]
        intro i j hi hj; simp [hi, hj]
      · rw [rs_mem_Rk1, ← hLdef]
        simp only [hKL', if_true, Bool.true_eq_false, iff_false, not_forall]
        exact ⟨j₀, c₁, hj₀L, hc₁L, by simp [hj₀, hc₁, hc₁L]⟩
      · intro j hj
        have hjL : j ≠ L := by rintro rfl; simp [hKL'] at hj
        simp [hj, hjL, hac j hj]
      · intro j hj
        by_cases hjL : j = L <;> simp [hj, hjL, hKL']
    · by_cases hsing : ∃ c₁, K c₁ = true ∧ c₁ ≠ L
      · have hj₁ : ∃ j₁, K j₁ = false ∧ a j₁ ≠ a j₀ := by
          by_contra hno; push_neg at hno; exact hconst ⟨hsing, hno⟩
        obtain ⟨j₁, hj₁, haj₁⟩ := hj₁
        have hj₁L : j₁ ≠ L := by rintro rfl; simp [hKL'] at hj₁
        right
        refine ⟨L, hKL', fun x hx y hy hag => ?_⟩
        have top : ∀ x ∈ Rk1 k, (∀ j, K j = false → x j = a j) → x L = true := by
          intro x hx hxa
          by_contra hxL
          have := hlow x hx hxa (by simpa using hxL) j₁ hj₁L
          rw [hxa j₁ hj₁] at this; exact haj₁ this
        rw [top x hx fun j hj => (hag j hj).1, top y hy fun j hj => (hag j hj).2]
      · push_neg at hsing
        exact rs_polarAt_of_split _ K a L hKL' fun x _ y _ _ hne j hj => by
          rw [hsing j hj]; exact hne

/-! ### `R₅` -/

def rs_rfourB (y : Fin 4 → Bool) : Bool :=
  let c0 := y 0 != y 1; let c1 := y 1 != y 2; let c2 := y 2 != y 3
  !(c0 && c1) && !(c0 && c2) && !(c1 && c2)

theorem rs_forall_fin4 {P : (Fin 4 → Bool) → Prop} :
    (∀ x, P x) ↔ ∀ b0 b1 b2 b3 : Bool, P ![b0, b1, b2, b3] := by
  constructor
  · intro h b0 b1 b2 b3; exact h _
  · intro h x
    have : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
    rw [this]; exact h _ _ _ _

theorem rs_mem_rfour (y : Fin 4 → Bool) : y ∈ Rfour ↔ rs_rfourB y = true := by
  simp only [Rfour, Finset.mem_filter, Finset.mem_univ, true_and]
  revert y
  rw [rs_forall_fin4]
  decide +kernel

/-- Bool-quintuple bridge for `decide +kernel` checks over `{0,1}⁵` (first proved in
Rk1_R5_halfDense_strictlyNonPolar). -/
theorem rs_forall_fin5 {P : (Fin 5 → Bool) → Prop} :
    (∀ x, P x) ↔ ∀ b0 b1 b2 b3 b4 : Bool, P ![b0, b1, b2, b3, b4] := by
  constructor
  · intro h b0 b1 b2 b3 b4; exact h _
  · intro h x
    have : x = ![x 0, x 1, x 2, x 3, x 4] := by funext i; fin_cases i <;> rfl
    rw [this]; exact h _ _ _ _ _

/-- The 16 points of `R₅`. -/
def rs_r5pts : List (Fin 5 → Bool) :=
  [![true, false, false, false, false],
    ![false, true, true, true, false],
    ![true, true, false, false, false],
    ![false, false, true, true, false],
    ![true, true, true, false, false],
    ![false, false, false, true, false],
    ![true, true, true, true, false],
    ![false, false, false, false, false],
    ![false, false, true, false, true],
    ![false, true, false, false, true],
    ![false, true, false, true, true],
    ![false, true, true, false, true],
    ![true, false, false, true, true],
    ![true, false, true, false, true],
    ![true, false, true, true, true],
    ![true, true, false, true, true]]

theorem rs_mem_R5 (z : Fin 5 → Bool) : z ∈ R5 ↔ z ∈ rs_r5pts := by
  unfold R5
  rw [rs_mem_reflProd_zero (m := 4), rs_mem_rfour]
  revert z
  rw [rs_forall_fin5]
  decide +kernel

/-- Polarity checker for the restrictions of `R₅`: kept coordinates `K`, fixed values `a`. -/
def rs_chkR5 (K a : Fin 5 → Bool) : Bool :=
  let sub := rs_r5pts.filter fun x => (List.finRange 5).all fun j => K j || (x j == a j)
  (sub.any fun x => sub.any fun y => (List.finRange 5).all fun j => !K j || (x j != y j)) ||
  (List.finRange 5).any fun c => K c && sub.all fun x => sub.all fun y => x c == y c

theorem rs_chkR5_sound (K a : Fin 5 → Bool) (h : rs_chkR5 K a = true) : PolarAt R5 K a := by
  simp only [rs_chkR5, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_filter,
    List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  rcases h with ⟨x, ⟨hx, hxa⟩, y, ⟨hy, hya⟩, hxy⟩ | ⟨c, hc, hall⟩
  · left
    refine ⟨x, (rs_mem_R5 x).2 hx, y, (rs_mem_R5 y).2 hy, fun j hj => ?_, fun j hj => ?_⟩
    · have h1 := hxa j; have h2 := hya j; simp [hj] at h1 h2; exact ⟨h1, h2⟩
    · have := hxy j; simp [hj] at this; exact this
  · right
    refine ⟨c, hc, fun x hx y hy hag => hall x ⟨(rs_mem_R5 x).1 hx, fun j => ?_⟩ y
      ⟨(rs_mem_R5 y).1 hy, fun j => ?_⟩⟩
    · cases hj : K j
      · simp [(hag j hj).1]
      · simp
    · cases hj : K j
      · simp [(hag j hj).2]
      · simp

theorem rs_chkR5_all : ∀ K a : Fin 5 → Bool, (∃ j, K j = false) → (∃ j, K j = true) →
    rs_chkR5 K a = true := by
  rw [rs_forall_fin5]
  intro b0 b1 b2 b3 b4
  rw [rs_forall_fin5]
  revert b0 b1 b2 b3 b4
  decide +kernel

/-- A proper restriction keeps some coordinate and fixes another. -/
theorem rs_kept_fixed {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) (ι : Fin m ↪ Fin n) :
    (∃ j, decide (∃ k, ι k = j) = false) ∧ ∃ j, decide (∃ k, ι k = j) = true := by
  refine ⟨?_, ⟨ι ⟨0, hm⟩, decide_eq_true ⟨_, rfl⟩⟩⟩
  by_contra h
  push_neg at h
  have hs : Function.Surjective ι := fun j => by simpa using h j
  have := Fintype.card_le_of_surjective ι hs
  simp at this; omega

theorem rs_strictlyNonPolar_of {n : ℕ} (S : Finset (Fin n → Bool)) (hnp : ¬ IsPolar S)
    (h : ∀ K a : Fin n → Bool, (∃ j, K j = false) → (∃ j, K j = true) → PolarAt S K a) :
    IsStrictlyNonPolar S := by
  refine ⟨hnp, fun m hm hmn ι a => rs_polar_restrict_of S ι a ?_⟩
  obtain ⟨h1, h2⟩ := rs_kept_fixed hm hmn ι
  exact h _ a h1 h2

end ResistantSets.Common

open ResistantSets ResistantSets.Common in
theorem solution :
    (∀ k : ℕ, 1 ≤ k → ResistantSets.IsHalfDense (ResistantSets.Rk1 k) ∧
        ResistantSets.IsStrictlyNonPolar (ResistantSets.Rk1 k)) ∧
      ResistantSets.IsHalfDense ResistantSets.R5 ∧ ResistantSets.IsStrictlyNonPolar ResistantSets.R5 := by
  refine ⟨fun k hk => ⟨rs_halfDense_reflProd_zero (m := k + 1) _, ?_⟩,
    rs_halfDense_reflProd_zero (m := 4) _, ?_⟩
  · refine rs_strictlyNonPolar_of _ ?_ (rs_Rk1_polarAt k hk)
    refine rs_reflProd_zero_nonpolar (m := k + 1) _ ?_ (by simp) (by simp) ?_
    · intro x
      simp only [Finset.mem_insert, Finset.mem_singleton, funext_iff, rs_cmpl_apply,
        Bool.not_eq_eq_eq_not, Bool.not_false, Bool.not_true]
      tauto
    · refine ⟨fun j => decide (j = 0), ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, funext_iff, not_or, not_forall]
      refine ⟨⟨0, by simp⟩, ⟨⟨1, by omega⟩, ?_⟩⟩
      simp [Fin.ext_iff]
  · refine rs_strictlyNonPolar_of _ ?_ (fun K a h1 h2 => rs_chkR5_sound K a (rs_chkR5_all K a h1 h2))
    refine rs_reflProd_zero_nonpolar (m := 4) _ ?_ ?_ ?_ ⟨![false, true, false, false], ?_⟩
    · simp only [rs_mem_rfour]; rw [rs_forall_fin4]; decide +kernel
    · rw [rs_mem_rfour]; decide +kernel
    · rw [rs_mem_rfour]; decide +kernel
    · rw [rs_mem_rfour]; decide +kernel
