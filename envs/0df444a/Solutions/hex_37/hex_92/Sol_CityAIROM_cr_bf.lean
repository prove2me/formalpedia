-- Prove2me | solution 1 for CityAIROM.cr_bf
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:19:19.50013+00:00
-- url     : https://prove2.me/submissions/496ba2be-e601-47ad-b2a2-bb5dd825c168

import Mathlib
import Definitions.hex_c9.hex_5e.Def_CityAIROM

-- ===== Basics =====
set_option linter.unusedSectionVars false

namespace CityAIROM.PSol

namespace OComp
variable {Q R α β : Type}

@[simp] lemma eval_ret' (O : Q → R) (a : α) : (OComp.ret a : OComp Q R α).eval O = a := rfl
@[simp] lemma eval_query' (O : Q → R) (q : Q) (k : R → OComp Q R α) :
    (OComp.query q k).eval O = (k (O q)).eval O := rfl
@[simp] lemma queries_ret' (O : Q → R) (a : α) : (OComp.ret a : OComp Q R α).queries O = [] := rfl
@[simp] lemma queries_query' (O : Q → R) (q : Q) (k : R → OComp Q R α) :
    (OComp.query q k).queries O = q :: (k (O q)).queries O := rfl

lemma eval_bind' (O : Q → R) (c : OComp Q R α) (f : α → OComp Q R β) :
    (c.bind f).eval O = (f (c.eval O)).eval O := by
  induction c with
  | ret a => rfl
  | query q k ih => exact ih (O q)

lemma queries_bind' (O : Q → R) (c : OComp Q R α) (f : α → OComp Q R β) :
    (c.bind f).queries O = c.queries O ++ (f (c.eval O)).queries O := by
  induction c with
  | ret a => rfl
  | query q k ih =>
    show q :: ((k (O q)).bind f).queries O = q :: ((k (O q)).queries O ++ _)
    rw [ih]
    rfl

end OComp

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

open Finset

/-- The set of oracles consistent with `f`. -/
noncomputable def cons (f : X → Option Y) : Finset (X → Y) := by
  classical
  exact Finset.univ.filter (Consistent f)

lemma mem_cons {f : X → Option Y} {H : X → Y} : H ∈ cons f ↔ Consistent f H := by
  classical
  unfold cons
  simp

lemma cons_eq_pi (f : X → Option Y) :
    cons f = Fintype.piFinset fun x => match f x with
      | none => (Finset.univ : Finset Y)
      | some y => {y} := by
  ext H
  rw [mem_cons, Fintype.mem_piFinset]
  constructor
  · intro h x
    cases hx : f x with
    | none => simp
    | some y => simp [h x y hx]
  · intro h x y hx
    have := h x
    rw [hx] at this
    simpa using this

lemma card_cons (f : X → Option Y) :
    (cons f).card = Fintype.card Y ^ (Finset.univ.filter fun x => f x = none).card := by
  rw [cons_eq_pi, Fintype.card_piFinset]
  have : ∀ x, ((match f x with
      | none => (Finset.univ : Finset Y)
      | some y => {y}) : Finset Y).card = if f x = none then Fintype.card Y else 1 := by
    intro x
    cases f x <;> simp
  simp only [this]
  rw [Finset.prod_ite]
  simp

lemma consistent_update_iff {f : X → Option Y} {x : X} (hx : f x = none) (y : Y) (H : X → Y) :
    Consistent (Function.update f x (some y)) H ↔ Consistent f H ∧ H x = y := by
  constructor
  · intro h
    refine ⟨fun z w hz => ?_, h x y (by simp)⟩
    have hzx : z ≠ x := by rintro rfl; rw [hx] at hz; cases hz
    exact h z w (by rw [Function.update_of_ne hzx]; exact hz)
  · rintro ⟨h, hxy⟩ z w hz
    by_cases hzx : z = x
    · subst hzx
      simp at hz
      rw [hxy, hz]
    · rw [Function.update_of_ne hzx] at hz
      exact h z w hz

lemma card_cons_update {f : X → Option Y} {x : X} (hx : f x = none) (y : Y) :
    (cons (Function.update f x (some y))).card * Fintype.card Y = (cons f).card := by
  rw [card_cons, card_cons]
  have h1 : (Finset.univ.filter fun z => Function.update f x (some y) z = none) =
      (Finset.univ.filter fun z => f z = none).erase x := by
    ext z
    by_cases hzx : z = x
    · subst hzx; simp
    · simp [hzx, Function.update_of_ne hzx]
  rw [h1, Finset.card_erase_of_mem (by simp [hx]), ← pow_succ]
  congr 1
  have : 0 < (Finset.univ.filter fun z => f z = none).card :=
    Finset.card_pos.mpr ⟨x, by simp [hx]⟩
  omega

/-- Fiber decomposition of a consistent set along an unfixed point. -/
lemma card_cons_filter_split {f : X → Option Y} {x : X} (hx : f x = none) (E : (X → Y) → Prop)
    [DecidablePred E] :
    ((cons f).filter E).card =
      ∑ y : Y, ((cons (Function.update f x (some y))).filter E).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun H => H x) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  ext H
  simp only [Finset.mem_filter, mem_cons, consistent_update_iff hx]
  tauto

/-- `fixOf I v` fixes exactly the points of `I`, to the values of `v`. -/
def fixOf (I : Finset X) (v : X → Y) : X → Option Y := fun x => if x ∈ I then some (v x) else none

lemma fixedCard_fixOf (I : Finset X) (v : X → Y) : fixedCard (fixOf I v) = I.card := by
  unfold fixedCard fixOf
  congr 1
  ext x
  by_cases h : x ∈ I <;> simp [h]

lemma mem_cons_fixOf {I : Finset X} {v : X → Y} {H : X → Y} :
    H ∈ cons (fixOf I v) ↔ ∀ x ∈ I, H x = v x := by
  rw [mem_cons]
  constructor
  · intro h x hx
    exact h x (v x) (by simp [fixOf, hx])
  · intro h x y hxy
    unfold fixOf at hxy
    by_cases hx : x ∈ I
    · simp [hx] at hxy; rw [h x hx, hxy]
    · simp [hx] at hxy

lemma card_cons_fixOf (I : Finset X) (v : X → Y) :
    (cons (fixOf I v)).card * Fintype.card Y ^ I.card = Fintype.card Y ^ Fintype.card X := by
  rw [card_cons]
  have : (Finset.univ.filter fun x => fixOf I v x = none) = Iᶜ := by
    ext x; by_cases h : x ∈ I <;> simp [fixOf, h]
  rw [this, Finset.card_compl, ← pow_add, Nat.sub_add_cancel (Finset.card_le_univ I)]

end CityAIROM.PSol

-- ===== DenseBF =====
set_option linter.unusedSectionVars false

namespace CityAIROM.PSol

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

open Finset

theorem dense_aux (c : OComp X Y Bool) : ∀ (t : ℕ) (f : X → Option Y) (B : Finset (X → Y))
    (K : ℝ), (∀ H ∈ B, Consistent f H) →
    (∀ H, Consistent f H → (c.queries H).length ≤ t) →
    (∀ J : Finset X, (∀ x ∈ J, f x = none) → J.card ≤ t → ∀ w : X → Y,
      ((B.filter fun H => ∀ x ∈ J, H x = w x).card : ℝ) * (Fintype.card Y : ℝ) ^ J.card ≤ K) →
    ((B.filter fun H => c.eval H = true).card : ℝ) * ((cons f).card : ℝ) ≤
      K * (((cons f).filter fun H => c.eval H = true).card : ℝ) := by
  induction c with
  | ret b =>
    intro t f B K hB hq hK
    by_cases hC : (cons f).Nonempty
    · obtain ⟨H0, -⟩ := hC
      have h0 := hK ∅ (by simp) (by simp) H0
      simp at h0
      cases b
      · simp
      · simp only [OComp.eval_ret', Finset.filter_true]
        exact mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hC
      simp [hC]
  | query x k ih =>
    intro t f B K hB hq hK
    by_cases hC : (cons f).Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty] at hC
      simp [hC]
    obtain ⟨H0, hH0⟩ := hC
    have hH0' := mem_cons.mp hH0
    have ht := hq H0 hH0'
    simp only [OComp.queries_query', List.length_cons] at ht
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    cases hfx : f x with
    | some y =>
      have hB' : ∀ H ∈ B, H x = y := fun H hH => hB H hH x y hfx
      have e1 : (B.filter fun H => (OComp.query x k).eval H = true) =
          B.filter fun H => (k y).eval H = true := by
        refine Finset.filter_congr fun H hH => ?_
        simp [hB' H hH]
      have e2 : ((cons f).filter fun H => (OComp.query x k).eval H = true) =
          (cons f).filter fun H => (k y).eval H = true := by
        refine Finset.filter_congr fun H hH => ?_
        simp [mem_cons.mp hH x y hfx]
      rw [e1, e2]
      refine ih y t' f B K hB (fun H hH => ?_) (fun J hJ hJt w => hK J hJ (by omega) w)
      have := hq H hH
      simp only [OComp.queries_query', List.length_cons, hH x y hfx] at this
      omega
    | none =>
      have hMpos : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr ⟨H0 x⟩
      have hM : (0 : ℝ) < Fintype.card Y := by exact_mod_cast hMpos
      set M : ℝ := (Fintype.card Y : ℝ)
      -- per-branch bound
      have hbr : ∀ y : Y,
          (((B.filter fun H => H x = y).filter fun H => (k y).eval H = true).card : ℝ) *
              ((cons (Function.update f x (some y))).card : ℝ) ≤
            K / M * (((cons (Function.update f x (some y))).filter
              fun H => (k y).eval H = true).card : ℝ) := by
        intro y
        refine ih y t' (Function.update f x (some y)) (B.filter fun H => H x = y) (K / M)
          ?_ ?_ ?_
        · intro H hH
          rw [Finset.mem_filter] at hH
          exact (consistent_update_iff hfx y H).mpr ⟨hB H hH.1, hH.2⟩
        · intro H hH
          rw [consistent_update_iff hfx] at hH
          have := hq H hH.1
          simp only [OComp.queries_query', List.length_cons, hH.2] at this
          omega
        · intro J hJ hJt w
          have hxJ : x ∉ J := by
            intro hx
            have := hJ x hx
            simp at this
          have hJ' : ∀ z ∈ insert x J, f z = none := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hfx
            · have := hJ z hz
              have hzx : z ≠ x := fun h => hxJ (h ▸ hz)
              rwa [Function.update_of_ne hzx] at this
          have h := hK (insert x J) hJ' (by rw [Finset.card_insert_of_notMem hxJ]; omega)
            (Function.update w x y)
          rw [Finset.card_insert_of_notMem hxJ, pow_succ] at h
          have e : ((B.filter fun H => H x = y).filter fun H => ∀ z ∈ J, H z = w z) =
              B.filter fun H => ∀ z ∈ insert x J, H z = Function.update w x y z := by
            rw [Finset.filter_filter]
            refine Finset.filter_congr fun H _ => ?_
            constructor
            · rintro ⟨h1, h2⟩ z hz
              rcases Finset.mem_insert.mp hz with rfl | hz
              · simp [h1]
              · have hzx : z ≠ x := fun h => hxJ (h ▸ hz)
                rw [Function.update_of_ne hzx]; exact h2 z hz
            · intro h
              refine ⟨by simpa using h x (Finset.mem_insert_self _ _), fun z hz => ?_⟩
              have hzx : z ≠ x := fun h => hxJ (h ▸ hz)
              have := h z (Finset.mem_insert_of_mem hz)
              rwa [Function.update_of_ne hzx] at this
          rw [e, le_div_iff₀ hM]
          linarith
      -- assemble
      have eL : ((B.filter fun H => (OComp.query x k).eval H = true).card : ℝ) =
          ∑ y : Y, (((B.filter fun H => H x = y).filter fun H => (k y).eval H = true).card : ℝ) := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun H => H x) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        push_cast
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 2
        ext H
        by_cases hy : H x = y
        · subst hy; simp; exact Finset.mem_filter
        · simp [hy]
      have eR : (((cons f).filter fun H => (OComp.query x k).eval H = true).card : ℝ) =
          ∑ y : Y, (((cons (Function.update f x (some y))).filter
            fun H => (k y).eval H = true).card : ℝ) := by
        rw [card_cons_filter_split hfx]
        push_cast
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 2
        refine Finset.filter_congr fun H hH => ?_
        rw [mem_cons, consistent_update_iff hfx] at hH
        simp [hH.2]
      have eC : ∀ y : Y, ((cons f).card : ℝ) =
          ((cons (Function.update f x (some y))).card : ℝ) * M := by
        intro y
        rw [← card_cons_update hfx y]
        push_cast; rfl
      rw [eL, eR, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [eC y, ← mul_assoc]
      have := hbr y
      calc _ ≤ K / M * (((cons (Function.update f x (some y))).filter
              fun H => (k y).eval H = true).card : ℝ) * M :=
            mul_le_mul_of_nonneg_right this hM.le
        _ = _ := by field_simp

/-- `probOn` as a sum over coins. -/
lemma probOn_eq {Ω : Type} [Fintype Ω] (B : Finset (X → Y)) (E : (X → Y) → Ω → Prop)
    [∀ H ω, Decidable (E H ω)] :
    probOn B E = (∑ ω : Ω, ((B.filter fun H => E H ω).card : ℝ)) /
      ((B.card : ℝ) * (Fintype.card Ω : ℝ)) := by
  unfold probOn
  congr 1
  rw [Finset.card_filter, Finset.sum_product_right]
  push_cast
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.card_filter]
  push_cast
  rfl

/-- `probBF` as a sum over coins. -/
lemma probBF_eq {Ω : Type} [Fintype Ω] (f : X → Option Y) (E : (X → Y) → Ω → Prop)
    [∀ H ω, Decidable (E H ω)] :
    probBF f E = (∑ ω : Ω, (((cons f).filter fun H => E H ω).card : ℝ)) /
      (((cons f).card : ℝ) * (Fintype.card Ω : ℝ)) := by
  classical
  unfold probBF
  have h1 : ∀ inst, (@Finset.filter _ (fun p : (X → Y) × Ω => Consistent f p.1 ∧ E p.1 p.2)
      inst Finset.univ) = (cons f ×ˢ Finset.univ).filter fun p => E p.1 p.2 := by
    intro inst; ext p; simp [mem_cons]
  have h2 : ∀ inst, (@Finset.filter _ (fun p : (X → Y) × Ω => Consistent f p.1) inst
      Finset.univ) = cons f ×ˢ Finset.univ := by
    intro inst; ext p; simp [mem_cons]
  rw [h1, h2, Finset.card_product, Finset.card_univ]
  congr 1
  · rw [Finset.card_filter, Finset.sum_product_right]
    push_cast
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.card_filter]
    push_cast
    rfl
  · push_cast; rfl

theorem dense_bf' {Ω : Type} [Fintype Ω] {T : ℕ} (G : Ω → OComp X Y Bool)
    (hG : ∀ ω, (G ω).QueryBounded T)
    (f : X → Option Y) (B : Finset (X → Y)) (hBne : B.Nonempty)
    (hB : ∀ H ∈ B, Consistent f H) (c : ℝ)
    (hc : ∀ J : Finset X, (∀ x ∈ J, f x = none) → J.card ≤ T → ∀ w : X → Y,
      ((B.filter fun H => ∀ x ∈ J, H x = w x).card : ℝ) * (Fintype.card Y : ℝ) ^ J.card ≤
        c * (B.card : ℝ)) :
    probOn B (fun H ω => (G ω).eval H = true) ≤
      c * probBF f (fun H ω => (G ω).eval H = true) := by
  classical
  rw [probOn_eq, probBF_eq]
  obtain ⟨H0, hH0⟩ := hBne
  have hCpos : (0 : ℝ) < (cons f).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨H0, mem_cons.mpr (hB H0 hH0)⟩
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr ⟨H0, hH0⟩
  rcases (Nat.eq_zero_or_pos (Fintype.card Ω)) with hΩ | hΩ
  · simp [hΩ]
  have hΩ' : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast hΩ
  have key : ∀ ω, ((B.filter fun H => (G ω).eval H = true).card : ℝ) * ((cons f).card : ℝ) ≤
      (c * B.card) * (((cons f).filter fun H => (G ω).eval H = true).card : ℝ) :=
    fun ω => dense_aux (G ω) T f B _ hB (fun H _ => hG ω H) hc
  have hsum : (∑ ω : Ω, ((B.filter fun H => (G ω).eval H = true).card : ℝ)) *
      ((cons f).card : ℝ) ≤ (c * B.card) *
        ∑ ω : Ω, (((cons f).filter fun H => (G ω).eval H = true).card : ℝ) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun ω _ => key ω
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ (c * B.card) * (∑ ω : Ω, (((cons f).filter fun H => (G ω).eval H = true).card : ℝ))
        / ((cons f).card : ℝ) := by rw [le_div_iff₀ hCpos]; exact hsum
    _ = _ := by field_simp

end CityAIROM.PSol

-- ===== Birthday =====
set_option linter.unusedSectionVars false

namespace CityAIROM.PSol

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

open Finset Classical

/-- No two distinct watched points are fixed to the same value. -/
def NoColl (U : Finset X) (f : X → Option Y) : Prop :=
  ∀ z ∈ U, ∀ z' ∈ U, z ≠ z' → ∀ y, f z = some y → f z' ≠ some y

/-- A collision among the watched points that are fixed or queried. -/
def CollE (U : Finset X) (f : X → Option Y) {α : Type} (c : OComp X Y α) (H : X → Y) : Prop :=
  ∃ z z', z ≠ z' ∧ z ∈ U ∧ z' ∈ U ∧ ((f z).isSome ∨ z ∈ c.queries H) ∧
    ((f z').isSome ∨ z' ∈ c.queries H) ∧ H z = H z'

/-- Values taken by `f` on watched points. -/
noncomputable def vals (U : Finset X) (f : X → Option Y) : Finset Y :=
  Finset.univ.filter fun y => ∃ z ∈ U, f z = some y

lemma collE_fixed {U : Finset X} {f : X → Option Y} {α : Type} {x : X} {k : Y → OComp X Y α}
    {y : Y} (hfx : f x = some y) (H : X → Y) (hH : H x = y) :
    CollE U f (OComp.query x k) H ↔ CollE U f (k y) H := by
  unfold CollE
  simp only [OComp.queries_query', List.mem_cons, hH]
  have key : ∀ z, ((f z).isSome = true ∨ z = x ∨ z ∈ (k y).queries H) ↔
      ((f z).isSome = true ∨ z ∈ (k y).queries H) := by
    intro z
    constructor
    · rintro (h | rfl | h)
      · exact Or.inl h
      · exact Or.inl (by rw [hfx]; rfl)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  simp only [key]

lemma collE_update {U : Finset X} {f : X → Option Y} {α : Type} {x : X} {k : Y → OComp X Y α}
    (hfx : f x = none) (y : Y) (H : X → Y) (hH : H x = y) :
    CollE U f (OComp.query x k) H ↔ CollE U (Function.update f x (some y)) (k y) H := by
  unfold CollE
  simp only [OComp.queries_query', List.mem_cons, hH]
  have key : ∀ z, ((f z).isSome = true ∨ z = x ∨ z ∈ (k y).queries H) ↔
      ((Function.update f x (some y) z).isSome = true ∨ z ∈ (k y).queries H) := by
    intro z
    by_cases hz : z = x
    · subst hz; simp
    · simp [hz, Function.update_of_ne hz]
  simp only [key]

theorem birthday_aux {α : Type} (U : Finset X) (c : OComp X Y α) : ∀ (t : ℕ) (f : X → Option Y),
    NoColl U f → (∀ H, Consistent f H → (c.queries H).length ≤ t) →
    2 * ((cons f).filter (CollE U f c)).card * Fintype.card Y ≤
      (2 * (vals U f).card * t + t * (t - 1)) * (cons f).card := by
  induction c with
  | ret a =>
    intro t f hN hq
    have : ((cons f).filter (CollE U f (OComp.ret a))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro H hH hC
      obtain ⟨z, z', hne, hz, hz', h1, h2, heq⟩ := hC
      simp only [OComp.queries_ret', List.not_mem_nil, or_false] at h1 h2
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h1
      obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.mp h2
      have hc := mem_cons.mp hH
      have e1 := hc z y hy
      have e2 := hc z' y' hy'
      apply hN z hz z' hz' hne y hy
      rw [hy', ← e2, ← heq, e1]
    rw [this]; simp
  | query x k ih =>
    intro t f hN hq
    by_cases hC : (cons f).Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty] at hC
      simp [hC]
    obtain ⟨H0, hH0⟩ := hC
    have ht := hq H0 (mem_cons.mp hH0)
    simp only [OComp.queries_query', List.length_cons] at ht
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    cases hfx : f x with
    | some y =>
      have e : (cons f).filter (CollE U f (OComp.query x k)) =
          (cons f).filter (CollE U f (k y)) := by
        refine Finset.filter_congr fun H hH => ?_
        exact collE_fixed hfx H (mem_cons.mp hH x y hfx)
      rw [e]
      have := ih y t' f hN (fun H hH => by
        have := hq H hH
        simp only [OComp.queries_query', List.length_cons, hH x y hfx] at this
        omega)
      refine le_trans this (Nat.mul_le_mul_right _ ?_)
      have : t' * (t' - 1) ≤ (t' + 1) * (t' + 1 - 1) := Nat.mul_le_mul (by omega) (by omega)
      have : 2 * (vals U f).card * t' ≤ 2 * (vals U f).card * (t' + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    | none =>
      set V := vals U f
      set m := V.card
      set M := Fintype.card Y
      let Q := 2 * (m + 1) * t' + t' * (t' - 1)
      have hbr : ∀ y : Y, 2 * ((cons (Function.update f x (some y))).filter
          (CollE U (Function.update f x (some y)) (k y))).card * M ≤
          (if y ∈ V then 2 * (cons f).card else 0) +
            Q * (cons (Function.update f x (some y))).card := by
        intro y
        by_cases hyV : y ∈ V
        · rw [if_pos hyV, ← card_cons_update hfx y]
          have := Finset.card_filter_le (cons (Function.update f x (some y)))
            (CollE U (Function.update f x (some y)) (k y))
          have := Nat.mul_le_mul_right (2 * M) this
          nlinarith
        · rw [if_neg hyV, zero_add]
          have hN' : NoColl U (Function.update f x (some y)) := by
            intro z hz z' hz' hne y' h1 h2
            by_cases hzx : z = x
            · subst hzx
              have hz'x : z' ≠ z := fun h => hne h.symm
              rw [Function.update_self] at h1
              rw [Function.update_of_ne hz'x] at h2
              cases h1
              exact hyV (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z', hz', h2⟩)
            · rw [Function.update_of_ne hzx] at h1
              by_cases hz'x : z' = x
              · subst hz'x
                rw [Function.update_self] at h2
                cases h2
                exact hyV (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, h1⟩)
              · rw [Function.update_of_ne hz'x] at h2
                exact hN z hz z' hz' hne y' h1 h2
          have hV : (vals U (Function.update f x (some y))).card ≤ m + 1 := by
            have : vals U (Function.update f x (some y)) ⊆ insert y V := by
              intro y' hy'
              obtain ⟨z, hz, hzy⟩ := (Finset.mem_filter.mp hy').2
              by_cases hzx : z = x
              · subst hzx; rw [Function.update_self] at hzy; cases hzy; simp
              · rw [Function.update_of_ne hzx] at hzy
                exact Finset.mem_insert_of_mem
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, hzy⟩)
            exact le_trans (Finset.card_le_card this) (Finset.card_insert_le _ _)
          have := ih y t' (Function.update f x (some y)) hN' (fun H hH => by
            rw [consistent_update_iff hfx] at hH
            have := hq H hH.1
            simp only [OComp.queries_query', List.length_cons, hH.2] at this
            omega)
          refine le_trans this (Nat.mul_le_mul_right _ ?_)
          have : 2 * (vals U (Function.update f x (some y))).card * t' ≤ 2 * (m + 1) * t' :=
            Nat.mul_le_mul_right _ (by omega)
          omega
      -- assemble
      have eL : ((cons f).filter (CollE U f (OComp.query x k))).card =
          ∑ y : Y, ((cons (Function.update f x (some y))).filter
            (CollE U (Function.update f x (some y)) (k y))).card := by
        rw [card_cons_filter_split hfx]
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        refine Finset.filter_congr fun H hH => ?_
        rw [mem_cons, consistent_update_iff hfx] at hH
        exact collE_update hfx y H hH.2
      have eC : ∑ y : Y, (cons (Function.update f x (some y))).card = (cons f).card := by
        have := card_cons_filter_split (E := fun _ => True) hfx
        simpa using this.symm
      have eV : ∑ y : Y, (if y ∈ V then 2 * (cons f).card else 0) = 2 * (cons f).card * m := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        have : (Finset.univ.filter fun y => y ∈ V) = V := by ext; simp
        rw [this]; ring
      calc 2 * ((cons f).filter (CollE U f (OComp.query x k))).card * M
          = ∑ y : Y, 2 * ((cons (Function.update f x (some y))).filter
            (CollE U (Function.update f x (some y)) (k y))).card * M := by
            rw [eL, Finset.mul_sum, Finset.sum_mul]
        _ ≤ ∑ y : Y, ((if y ∈ V then 2 * (cons f).card else 0) +
            Q * (cons (Function.update f x (some y))).card) := Finset.sum_le_sum fun y _ => hbr y
        _ = 2 * (cons f).card * m + Q * (cons f).card := by
            rw [Finset.sum_add_distrib, eV, ← Finset.mul_sum, eC]
        _ = (2 * m * (t' + 1) + (t' + 1) * (t' + 1 - 1)) * (cons f).card := by
            simp only [Q]
            rcases t' with _ | s
            · simp; ring
            · simp only [Nat.add_sub_cancel]; ring

end CityAIROM.PSol

-- ===== CrBF =====
set_option linter.unusedSectionVars false

namespace CityAIROM.PSol

open Finset

lemma crGame_queries {K X Y : Type} [DecidableEq X] [DecidableEq Y] (B : K → OComp (K × X) Y (X × X)) (a : K)
    (H : K × X → Y) :
    (crGame B a).queries H = (B a).queries H ++
      [(a, ((B a).eval H).1), (a, ((B a).eval H).2)] := by
  unfold crGame
  rw [OComp.queries_bind']
  rfl

lemma crGame_eval {K X Y : Type} [DecidableEq X] [DecidableEq Y]
    (B : K → OComp (K × X) Y (X × X)) (a : K) (H : K × X → Y) :
    (crGame B a).eval H = decide (((B a).eval H).1 ≠ ((B a).eval H).2 ∧
      H (a, ((B a).eval H).1) = H (a, ((B a).eval H).2)) := by
  unfold crGame
  rw [OComp.eval_bind']
  rfl

lemma crGame_queryBounded {K X Y : Type} [DecidableEq X] [DecidableEq Y] (B : K → OComp (K × X) Y (X × X)) {T : ℕ}
    (hB : ∀ a, (B a).QueryBounded T) (a : K) : (crGame B a).QueryBounded (T + 2) := by
  intro H
  rw [crGame_queries, List.length_append]
  have := hB a H
  simp only [List.length_cons, List.length_nil]
  omega

theorem cr_bf' {K X Y : Type} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {T P : ℕ} (B : K → OComp (K × X) Y (X × X))
    (hB : ∀ a, (B a).QueryBounded T) (f : K × X → Option Y) (hf : fixedCard f ≤ P) :
    probBF f (fun H a => (crGame B a).eval H = true) ≤
      (P : ℝ) / (Fintype.card K : ℝ) +
        ((T + 2) * (T + 1) : ℕ) / (2 * (Fintype.card Y : ℝ)) := by
  classical
  rw [probBF_eq]
  set C := cons f
  set M := Fintype.card Y
  have hRHS : 0 ≤ (P : ℝ) / (Fintype.card K : ℝ) +
      ((T + 2) * (T + 1) : ℕ) / (2 * (M : ℝ)) := by positivity
  rcases Nat.eq_zero_or_pos (C.card * Fintype.card K) with h0 | hpos
  · have : ((C.card : ℝ) * (Fintype.card K : ℝ)) = 0 := by exact_mod_cast h0
    rw [this, div_zero]; exact hRHS
  have hpos' : (0 : ℝ) < (C.card : ℝ) * (Fintype.card K : ℝ) := by exact_mod_cast hpos
  have hCpos : (0 : ℝ) < C.card := by
    have : 0 < C.card := Nat.pos_of_mul_pos_right hpos
    exact_mod_cast this
  have hKpos : (0 : ℝ) < Fintype.card K := by
    have : 0 < Fintype.card K := Nat.pos_of_mul_pos_left hpos
    exact_mod_cast this
  -- touched salts
  let TS : Finset K := Finset.univ.filter fun a => ∃ x, (f (a, x)).isSome
  have hTS : TS.card ≤ P := by
    refine le_trans ?_ hf
    unfold fixedCard
    have : TS ⊆ (Finset.univ.filter fun p : K × X => (f p).isSome).image Prod.fst := by
      intro a ha
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp ha).2
      exact Finset.mem_image.mpr ⟨(a, x), by simp [hx], rfl⟩
    exact le_trans (Finset.card_le_card this) Finset.card_image_le
  -- untouched salts
  have hun : ∀ a, a ∉ TS → ((C.filter fun H => (crGame B a).eval H = true).card : ℝ) ≤
      ((T + 2) * (T + 1) : ℕ) * C.card / (2 * (M : ℝ)) := by
    intro a ha
    rcases Nat.eq_zero_or_pos M with hM | hM
    · have : C.filter (fun H => (crGame B a).eval H = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro H _ _
        have : IsEmpty Y := Fintype.card_eq_zero_iff.mp hM
        exact this.false (H (a, ((B a).eval H).1))
      rw [this]; simp; positivity
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    let U : Finset (K × X) := Finset.univ.filter fun p => p.1 = a
    have hU : ∀ z ∈ U, f z = none := by
      intro z hz
      have hz1 : z.1 = a := (Finset.mem_filter.mp hz).2
      by_contra hne
      apply ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2, ?_⟩
      rw [← hz1]
      exact Option.ne_none_iff_isSome.mp hne
    have hN : NoColl U f := by
      intro z hz _ _ _ y h1
      rw [hU z hz] at h1; cases h1
    have hV : vals U f = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨z, hz, hzy⟩ := (Finset.mem_filter.mp hy).2
      rw [hU z hz] at hzy; cases hzy
    have hb := birthday_aux U (crGame B a) (T + 2) f hN
      (fun H _ => crGame_queryBounded B hB a H)
    rw [hV, Finset.card_empty] at hb
    simp only [mul_zero, zero_mul, zero_add, Nat.add_sub_cancel] at hb
    have hsub : (C.filter fun H => (crGame B a).eval H = true) ⊆ C.filter (CollE U f (crGame B a)) := by
      intro H hH
      rw [Finset.mem_filter] at hH ⊢
      refine ⟨hH.1, ?_⟩
      have hw := hH.2
      rw [crGame_eval, decide_eq_true_eq] at hw
      refine ⟨(a, ((B a).eval H).1), (a, ((B a).eval H).2), ?_, by simp [U], by simp [U],
        Or.inr ?_, Or.inr ?_, hw.2⟩
      · intro h; exact hw.1 (Prod.ext_iff.mp h).2
      · rw [crGame_queries]; simp
      · rw [crGame_queries]; simp
    have h1 := Finset.card_le_card hsub
    have h2 : 2 * (C.filter fun H => (crGame B a).eval H = true).card * M ≤
        (T + 2) * (T + 1) * C.card := by
      have := Nat.mul_le_mul_right M (Nat.mul_le_mul_left 2 h1)
      have e : T + 2 - 1 = T + 1 := by omega
      rw [e] at hb
      exact le_trans this hb
    rw [le_div_iff₀ (by positivity)]
    have : ((2 * (C.filter fun H => (crGame B a).eval H = true).card * M : ℕ) : ℝ) ≤
        (((T + 2) * (T + 1) * C.card : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at this ⊢
    linarith
  -- sum
  have hsum : (∑ a : K, ((C.filter fun H => (crGame B a).eval H = true).card : ℝ)) ≤
      (P : ℝ) * C.card + Fintype.card K * (((T + 2) * (T + 1) : ℕ) * C.card / (2 * (M : ℝ))) := by
    have hsplit : ∀ a : K, ((C.filter fun H => (crGame B a).eval H = true).card : ℝ) ≤
        (if a ∈ TS then (C.card : ℝ) else 0) +
          ((T + 2) * (T + 1) : ℕ) * C.card / (2 * (M : ℝ)) := by
      intro a
      have hnn : (0 : ℝ) ≤ ((T + 2) * (T + 1) : ℕ) * C.card / (2 * (M : ℝ)) := by positivity
      by_cases ha : a ∈ TS
      · rw [if_pos ha]
        have : ((C.filter fun H => (crGame B a).eval H = true).card : ℝ) ≤ C.card := by
          exact_mod_cast Finset.card_filter_le _ _
        linarith
      · rw [if_neg ha, zero_add]; exact hun a ha
    refine le_trans (Finset.sum_le_sum fun a _ => hsplit a) ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.univ.filter fun a => a ∈ TS) = TS := by ext; simp
    rw [this]
    have : (TS.card : ℝ) ≤ P := by exact_mod_cast hTS
    nlinarith
  rw [div_le_iff₀ hpos']
  refine le_trans hsum (le_of_eq ?_)
  field_simp

end CityAIROM.PSol

open CityAIROM in
theorem solution {K X Y : Type} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {T P : ℕ} (B : K → OComp (K × X) Y (X × X))
    (hB : ∀ a, (B a).QueryBounded T) (f : K × X → Option Y) (hf : fixedCard f ≤ P) :
    probBF f (fun H a => (crGame B a).eval H = true) ≤
      (P : ℝ) / (Fintype.card K : ℝ) +
        ((T + 2) * (T + 1) : ℕ) / (2 * (Fintype.card Y : ℝ)) := by
  exact CityAIROM.PSol.cr_bf' B hB f hf
