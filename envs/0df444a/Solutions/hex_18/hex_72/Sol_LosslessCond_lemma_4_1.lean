-- Prove2me | solution 1 for LosslessCond.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:00:14.403045+00:00
-- url     : https://prove2.me/submissions/2cbf5475-f719-4532-8fb8-216b67d90532

import Mathlib
import Definitions.hex_06.hex_ba.Def_DetCCHard_commCost
import Definitions.hex_52.hex_3e.Def_DetCCHard_realRank

set_option autoImplicit false

namespace LC41

open DetCCHard


theorem pickLI {V ι : Type} [AddCommGroup V] [Module ℝ V] [Fintype ι] (v : ι → V) (q : ℕ)
    (hq : q ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range v))) :
    ∃ g : Fin q → ι, Function.Injective g ∧ LinearIndependent ℝ (fun j => v (g j)) := by
  classical
  obtain ⟨b, hbt, hspan, hli⟩ := exists_linearIndependent (K := ℝ) (t := Set.range v)
  haveI : Finite ↥b := (Set.finite_range v).subset hbt |>.to_subtype
  haveI : Fintype ↥b := Fintype.ofFinite _
  have hcard : q ≤ Fintype.card ↥b := by
    have h := finrank_span_eq_card hli
    rw [Subtype.range_coe, hspan] at h
    rw [← Nat.card_eq_fintype_card] at h ⊢
    exact le_of_le_of_eq hq h
  have hemb : Nonempty (Fin q ↪ ↥b) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using hcard
  obtain ⟨e⟩ := hemb
  have hch : ∀ j : Fin q, ∃ i : ι, v i = (e j : V) := fun j => hbt (e j).2
  choose g hg using hch
  have hli2 : LinearIndependent ℝ (fun j => v (g j)) := by
    have : (fun j => v (g j)) = (Subtype.val : ↥b → V) ∘ e := by
      funext j; exact hg j
    rw [this]
    exact hli.comp e e.injective
  exact ⟨g, fun j j' h => hli2.injective (by simp [h]), hli2⟩

theorem minor {X Y : Type} [Fintype X] [Fintype Y] (A : Matrix X Y ℝ) (q : ℕ)
    (hq : q ≤ A.rank) :
    ∃ (f : Fin q → X) (g : Fin q → Y), Function.Injective f ∧ Function.Injective g ∧
      (A.submatrix f g).det ≠ 0 := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols] at hq
  obtain ⟨g, hg, hgli⟩ := pickLI A.col q hq
  set B : Matrix X (Fin q) ℝ := A.submatrix id g with hB
  have hBrank : B.rank = q := by
    have h1 : LinearIndependent ℝ B.transpose.row := hgli
    have h2 := h1.rank_matrix
    rw [Matrix.rank_transpose] at h2
    simpa using h2
  have hq2 : q ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range B.row)) := by
    rw [← Matrix.rank_eq_finrank_span_row, hBrank]
  obtain ⟨f, hf, hfli⟩ := pickLI B.row q hq2
  refine ⟨f, g, hf, hg, ?_⟩
  have hC : LinearIndependent ℝ (A.submatrix f g).row := hfli
  have hU := Matrix.linearIndependent_rows_iff_isUnit.1 hC
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hU).ne_zero

/-- A Boolean matrix of real rank `≤ r` has at most `2^r` distinct columns. -/
theorem cols_le {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) (r : ℕ)
    (hrank : realRank M ≤ r) [DecidableEq (X → Bool)] :
    (Finset.univ.image (fun (y : Y) (x : X) => M x y)).card ≤ 2 ^ r := by
  classical
  set A : Matrix X Y ℝ := Matrix.of fun x y => if M x y then (1 : ℝ) else 0 with hA
  have hr : A.rank ≤ r := hrank
  rw [Matrix.rank_eq_finrank_span_row] at hr
  obtain ⟨b, hbt, hspan, hli⟩ := exists_linearIndependent (K := ℝ) (t := Set.range A.row)
  haveI : Finite ↥b := hli.finite
  haveI : Fintype ↥b := Fintype.ofFinite _
  have hcard : Nat.card ↥b ≤ r := by
    have h := finrank_span_eq_card hli
    rw [Subtype.range_coe, hspan, ← Nat.card_eq_fintype_card] at h
    exact le_of_eq_of_le h.symm hr
  set Φ : Y → (↥b → Bool) := fun y v => decide (v.1 y = 1) with hΦ
  have hfac : ∀ y y', Φ y = Φ y' → (fun x => M x y) = (fun x => M x y') := by
    intro y y' h
    have hv : ∀ v ∈ b, v y = v y' := by
      intro v hv
      obtain ⟨x, rfl⟩ := hbt hv
      have := congrFun h ⟨A.row x, hv⟩
      simp only [hΦ, Matrix.row, hA, Matrix.of_apply] at this ⊢
      by_cases h1 : M x y <;> by_cases h2 : M x y' <;> simp [h1, h2] at this ⊢
    let ev : (Y → ℝ) →ₗ[ℝ] ℝ :=
      (LinearMap.proj y : (Y → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj y' : (Y → ℝ) →ₗ[ℝ] ℝ)
    have hker : Submodule.span ℝ b ≤ LinearMap.ker ev := by
      rw [Submodule.span_le]
      intro v hvb
      show ev v = 0
      show v y - v y' = 0
      rw [hv v hvb, sub_self]
    funext x
    have hx : A.row x ∈ LinearMap.ker ev := hker (by rw [hspan]; exact Submodule.subset_span ⟨x, rfl⟩)
    have hx' : A.row x y - A.row x y' = 0 := hx
    simp only [Matrix.row, hA, Matrix.of_apply] at hx'
    by_cases h1 : M x y <;> by_cases h2 : M x y' <;> simp [h1, h2] at hx' ⊢
  have hsub : (Finset.univ.image (fun (y : Y) (x : X) => M x y)).card
      ≤ (Finset.univ.image Φ).card := by
    apply Finset.card_le_card_of_surjOn
      (fun φ => if h : ∃ y, Φ y = φ then (fun x => M x h.choose) else fun _ => false)
    intro c hc
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hc
    refine ⟨Φ y, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ y)), ?_⟩
    have hex : ∃ y', Φ y' = Φ y := ⟨y, rfl⟩
    simp only [dif_pos hex]
    exact hfac _ _ hex.choose_spec
  refine le_trans hsub (le_trans (Finset.card_le_univ _) ?_)
  rw [Fintype.card_fun, Fintype.card_bool, ← Nat.card_eq_fintype_card]
  exact Nat.pow_le_pow_right (by norm_num) hcard


/-- Bob selects one of at most `2^k` protocols with `k` bits. -/
theorem select {X Y : Type} (M : X → Y → Bool) (s : ℕ) :
    ∀ (k : ℕ) (Qs : List (Protocol X Y)), Qs.length ≤ 2 ^ k → (∀ Q ∈ Qs, Q.depth ≤ s) →
      ∃ Q : Protocol X Y, Q.depth ≤ s + k ∧
        ∀ y, (∃ Q' ∈ Qs, ∀ x, Q'.eval x y = M x y) → ∀ x, Q.eval x y = M x y := by
  classical
  intro k
  induction k with
  | zero =>
    intro Qs hl hd
    match Qs, hl, hd with
    | [], _, _ => exact ⟨Protocol.leaf false, by simp [Protocol.depth], fun y ⟨Q', h, _⟩ => by simp at h⟩
    | [Q0], _, hd =>
      refine ⟨Q0, by simpa using hd Q0 (by simp), fun y ⟨Q', h, hc⟩ => ?_⟩
      simp at h; subst h; exact hc
    | _ :: _ :: _, hl, _ => simp at hl
  | succ k ih =>
    intro Qs hl hd
    obtain ⟨Q1, hd1, h1⟩ := ih (Qs.take (2 ^ k)) (by simp)
      (fun Q hQ => hd Q (List.mem_of_mem_take hQ))
    obtain ⟨Q2, hd2, h2⟩ := ih (Qs.drop (2 ^ k)) (by rw [List.length_drop, pow_succ] at *; omega)
      (fun Q hQ => hd Q (List.mem_of_mem_drop hQ))
    refine ⟨Protocol.bob
      (fun y => decide (¬ ∃ Q' ∈ Qs.take (2 ^ k), ∀ x, Q'.eval x y = M x y)) Q1 Q2, ?_, ?_⟩
    · show max Q1.depth Q2.depth + 1 ≤ s + (k + 1)
      have := max_le hd1 hd2; omega
    · intro y hy x
      show (if decide (¬ ∃ Q' ∈ Qs.take (2 ^ k), ∀ x, Q'.eval x y = M x y) = true
        then Q2.eval x y else Q1.eval x y) = M x y
      by_cases hc : ∃ Q' ∈ Qs.take (2 ^ k), ∀ x, Q'.eval x y = M x y
      · simp only [hc, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
        exact h1 y hc x
      · simp only [hc, not_false_eq_true, decide_true, if_true]
        obtain ⟨Q', hQ', hcor⟩ := hy
        rw [← List.take_append_drop (2 ^ k) Qs, List.mem_append] at hQ'
        rcases hQ' with h | h
        · exact absurd ⟨Q', h, hcor⟩ hc
        · exact h2 y ⟨Q', h, hcor⟩ x


/-- A trivial protocol correct on every row of a list. -/
theorem triv {X Y : Type} (M : X → Y → Bool) : ∀ l : List X,
    ∃ Q : Protocol X Y, ∀ x ∈ l, ∀ y, Q.eval x y = M x y := by
  classical
  intro l
  induction l with
  | nil => exact ⟨Protocol.leaf false, fun x hx => by simp at hx⟩
  | cons a l ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨Protocol.alice (fun x => decide (x = a)) Q
      (Protocol.bob (M a) (Protocol.leaf false) (Protocol.leaf true)), fun x hx y => ?_⟩
    show (if decide (x = a) = true then
        (if M a y = true then true else false) else Q.eval x y) = M x y
    by_cases hxa : x = a
    · subst hxa; simp
    · have : x ∈ l := by
        rcases List.mem_cons.1 hx with h | h
        · exact absurd h hxa
        · exact h
      simp [hxa, hQ x this y]

theorem cost_mem {X Y : Type} [Fintype X] (M : X → Y → Bool) (U : Set X) (V : Set Y) :
    ∃ P : Protocol X Y, P.depth ≤ commCost M U V ∧ ∀ x ∈ U, ∀ y ∈ V, P.eval x y = M x y := by
  have hne : {n : ℕ | ∃ P : Protocol X Y, P.depth ≤ n ∧
      ∀ x ∈ U, ∀ y ∈ V, P.eval x y = M x y}.Nonempty := by
    obtain ⟨Q, hQ⟩ := triv (Y := Y) M (Finset.univ : Finset X).toList
    exact ⟨Q.depth, Q, le_refl _, fun x _ y _ => hQ x (by simp) y⟩
  exact Nat.sInf_mem hne


open DetCCHard

/-- The real `0/1` matrix of a Boolean table. -/
noncomputable def bm {X Y : Type} (N : X → Y → Bool) : Matrix X Y ℝ :=
  Matrix.of fun x y => if N x y then (1 : ℝ) else 0

theorem rank_add_le {X Y : Type} [Fintype X] [Fintype Y] (A B : Matrix X Y ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols,
    Matrix.rank_eq_finrank_span_cols]
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [Submodule.span_le]
  rintro _ ⟨y, rfl⟩
  have : (A + B).col y = A.col y + B.col y := by funext x; rfl
  rw [this]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨y, rfl⟩) (Submodule.subset_span ⟨y, rfl⟩)

theorem rank_fun_left {X Y : Type} [Fintype X] [Fintype Y] (h : X → Bool) :
    (bm (fun x (_ : Y) => h x)).rank ≤ 1 := by
  have : bm (fun x (_ : Y) => h x)
      = Matrix.vecMulVec (fun x => if h x then (1 : ℝ) else 0) (fun _ => 1) := by
    ext x y; simp [bm, Matrix.vecMulVec_apply]
  rw [this]; exact Matrix.rank_vecMulVec_le _ _

theorem rank_fun_right {X Y : Type} [Fintype X] [Fintype Y] (h : Y → Bool) :
    (bm (fun (_ : X) y => h y)).rank ≤ 1 := by
  have : bm (fun (_ : X) y => h y)
      = Matrix.vecMulVec (fun _ => 1) (fun y => if h y then (1 : ℝ) else 0) := by
    ext x y; simp [bm, Matrix.vecMulVec_apply]
  rw [this]; exact Matrix.rank_vecMulVec_le _ _

theorem rank_alice {X Y : Type} [Fintype X] [Fintype Y] (f : X → Bool) (N0 N1 : X → Y → Bool) :
    (bm (fun x y => if f x then N1 x y else N0 x y)).rank ≤ (bm N1).rank + (bm N0).rank := by
  classical
  have : bm (fun x y => if f x then N1 x y else N0 x y)
      = Matrix.diagonal (fun x => if f x then (1 : ℝ) else 0) * bm N1
        + Matrix.diagonal (fun x => if f x then (0 : ℝ) else 1) * bm N0 := by
    ext x y
    simp only [bm, Matrix.of_apply, Matrix.add_apply, Matrix.diagonal_mul]
    by_cases hf : f x <;> simp [hf]
  rw [this]
  exact le_trans (rank_add_le _ _)
    (add_le_add (Matrix.rank_mul_le_right _ _) (Matrix.rank_mul_le_right _ _))

theorem rank_bob {X Y : Type} [Fintype X] [Fintype Y] (g : Y → Bool) (N0 N1 : X → Y → Bool) :
    (bm (fun x y => if g y then N1 x y else N0 x y)).rank ≤ (bm N1).rank + (bm N0).rank := by
  classical
  have : bm (fun x y => if g y then N1 x y else N0 x y)
      = bm N1 * Matrix.diagonal (fun y => if g y then (1 : ℝ) else 0)
        + bm N0 * Matrix.diagonal (fun y => if g y then (0 : ℝ) else 1) := by
    ext x y
    simp only [bm, Matrix.of_apply, Matrix.add_apply, Matrix.mul_diagonal]
    by_cases hg : g y <;> simp [hg]
  rw [this]
  exact le_trans (rank_add_le _ _)
    (add_le_add (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_left _ _))

theorem pow_step (d0 d1 : ℕ) (h : 1 ≤ max d0 d1) :
    2 ^ (d1 - 1) + 2 ^ (d0 - 1) ≤ 2 ^ (max d0 d1 + 1 - 1) := by
  have h0 : 2 ^ (d0 - 1) ≤ 2 ^ (max d0 d1 - 1) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right (le_max_left _ _) 1)
  have h1 : 2 ^ (d1 - 1) ≤ 2 ^ (max d0 d1 - 1) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right (le_max_right _ _) 1)
  have h2 : 2 ^ (max d0 d1 + 1 - 1) = 2 * 2 ^ (max d0 d1 - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

theorem rank_prot {X Y : Type} [Fintype X] [Fintype Y] : ∀ P : Protocol X Y,
    (bm P.eval).rank ≤ 2 ^ (P.depth - 1) := by
  intro P
  induction P with
  | leaf b => exact rank_fun_left (fun _ => b)
  | alice f p₀ p₁ ih0 ih1 =>
    by_cases hm : 1 ≤ max p₀.depth p₁.depth
    · refine le_trans (rank_alice f p₀.eval p₁.eval) (le_trans (add_le_add ih1 ih0) ?_)
      exact pow_step _ _ hm
    · have h0 : p₀.depth = 0 := by have := le_max_left p₀.depth p₁.depth; omega
      have h1 : p₁.depth = 0 := by have := le_max_right p₀.depth p₁.depth; omega
      cases p₀ with
      | leaf b0 =>
        cases p₁ with
        | leaf b1 =>
          exact le_trans (rank_fun_left (fun x => if f x then b1 else b0)) Nat.one_le_two_pow
        | alice _ _ _ => simp [Protocol.depth] at h1
        | bob _ _ _ => simp [Protocol.depth] at h1
      | alice _ _ _ => simp [Protocol.depth] at h0
      | bob _ _ _ => simp [Protocol.depth] at h0
  | bob g p₀ p₁ ih0 ih1 =>
    by_cases hm : 1 ≤ max p₀.depth p₁.depth
    · refine le_trans (rank_bob g p₀.eval p₁.eval) (le_trans (add_le_add ih1 ih0) ?_)
      exact pow_step _ _ hm
    · have h0 : p₀.depth = 0 := by have := le_max_left p₀.depth p₁.depth; omega
      have h1 : p₁.depth = 0 := by have := le_max_right p₀.depth p₁.depth; omega
      cases p₀ with
      | leaf b0 =>
        cases p₁ with
        | leaf b1 =>
          exact le_trans (rank_fun_right (fun y => if g y then b1 else b0)) Nat.one_le_two_pow
        | alice _ _ _ => simp [Protocol.depth] at h1
        | bob _ _ _ => simp [Protocol.depth] at h1
      | alice _ _ _ => simp [Protocol.depth] at h0
      | bob _ _ _ => simp [Protocol.depth] at h0

/-- `D(M) ≤ s` with `s ≥ 1` forces `rank ≤ 2^(s-1)`. -/
theorem rank_of_cost {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) (s : ℕ)
    (hs : 1 ≤ s) (hD : Dcost M ≤ s) : realRank M ≤ 2 ^ (s - 1) := by
  obtain ⟨P, hd, hP⟩ := cost_mem M Set.univ Set.univ
  have : bm M = bm P.eval := by
    ext x y; simp [bm, hP x (Set.mem_univ x) y (Set.mem_univ y)]
  show (bm M).rank ≤ _
  rw [this]
  exact le_trans (rank_prot P) (Nat.pow_le_pow_right (by norm_num)
    (Nat.sub_le_sub_right (le_trans hd hD) 1))

/-- Alice selects one of at most `2^k` protocols with `k` bits. -/
theorem aselect {X Y : Type} (M : X → Y → Bool) (s : ℕ) :
    ∀ (k : ℕ) (Qs : List (Protocol X Y)), Qs.length ≤ 2 ^ k → (∀ Q ∈ Qs, Q.depth ≤ s) →
      ∃ Q : Protocol X Y, Q.depth ≤ s + k ∧
        ∀ x, (∃ Q' ∈ Qs, ∀ y, Q'.eval x y = M x y) → ∀ y, Q.eval x y = M x y := by
  classical
  intro k
  induction k with
  | zero =>
    intro Qs hl hd
    match Qs, hl, hd with
    | [], _, _ => exact ⟨Protocol.leaf false, by simp [Protocol.depth], fun x ⟨Q', h, _⟩ => by simp at h⟩
    | [Q0], _, hd =>
      refine ⟨Q0, by simpa using hd Q0 (by simp), fun x ⟨Q', h, hc⟩ => ?_⟩
      simp at h; subst h; exact hc
    | _ :: _ :: _, hl, _ => simp at hl
  | succ k ih =>
    intro Qs hl hd
    obtain ⟨Q1, hd1, h1⟩ := ih (Qs.take (2 ^ k)) (by simp)
      (fun Q hQ => hd Q (List.mem_of_mem_take hQ))
    obtain ⟨Q2, hd2, h2⟩ := ih (Qs.drop (2 ^ k)) (by rw [List.length_drop, pow_succ] at *; omega)
      (fun Q hQ => hd Q (List.mem_of_mem_drop hQ))
    refine ⟨Protocol.alice
      (fun x => decide (¬ ∃ Q' ∈ Qs.take (2 ^ k), ∀ y, Q'.eval x y = M x y)) Q1 Q2, ?_, ?_⟩
    · show max Q1.depth Q2.depth + 1 ≤ s + (k + 1)
      have := max_le hd1 hd2; omega
    · intro x hx y
      show (if decide (¬ ∃ Q' ∈ Qs.take (2 ^ k), ∀ y, Q'.eval x y = M x y) = true
        then Q2.eval x y else Q1.eval x y) = M x y
      by_cases hc : ∃ Q' ∈ Qs.take (2 ^ k), ∀ y, Q'.eval x y = M x y
      · simp only [hc, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
        exact h1 x hc y
      · simp only [hc, not_false_eq_true, decide_true, if_true]
        obtain ⟨Q', hQ', hcor⟩ := hx
        rw [← List.take_append_drop (2 ^ k) Qs, List.mem_append] at hQ'
        rcases hQ' with h | h
        · exact absurd ⟨Q', h, hcor⟩ hc
        · exact h2 x ⟨Q', h, hcor⟩ y

theorem rowsCost {X Y : Type} (M : X → Y → Bool) (k : ℕ) (R : Finset X)
    (hR : R.card ≤ 2 ^ k) (hcov : ∀ x, ∃ x0 ∈ R, M x = M x0) : Dcost M ≤ k + 1 := by
  obtain ⟨Q, hd, hQ⟩ := aselect M 1 k
    (R.toList.map (fun x0 => Protocol.bob (M x0) (Protocol.leaf false) (Protocol.leaf true)))
    (by simpa using hR)
    (fun Q hQ => by
      obtain ⟨x0, -, rfl⟩ := List.mem_map.1 hQ
      simp [Protocol.depth])
  refine Nat.sInf_le ⟨Q, by omega, fun x _ y _ => hQ x ?_ y⟩
  obtain ⟨x0, hx0, hrow⟩ := hcov x
  refine ⟨_, List.mem_map.2 ⟨x0, Finset.mem_toList.2 hx0, rfl⟩, fun y => ?_⟩
  show (if M x0 y = true then true else false) = M x y
  rw [hrow]; cases M x0 y <;> rfl

theorem colsCost {X Y : Type} (M : X → Y → Bool) (k : ℕ) (R : Finset Y)
    (hR : R.card ≤ 2 ^ k) (hcov : ∀ y, ∃ y0 ∈ R, ∀ x, M x y = M x y0) : Dcost M ≤ k + 1 := by
  obtain ⟨Q, hd, hQ⟩ := select M 1 k
    (R.toList.map (fun y0 => Protocol.alice (fun x => M x y0)
      (Protocol.leaf false) (Protocol.leaf true)))
    (by simpa using hR)
    (fun Q hQ => by
      obtain ⟨y0, -, rfl⟩ := List.mem_map.1 hQ
      simp [Protocol.depth])
  refine Nat.sInf_le ⟨Q, by omega, fun x _ y _ => hQ y ?_ x⟩
  obtain ⟨y0, hy0, hcol⟩ := hcov y
  refine ⟨_, List.mem_map.2 ⟨y0, Finset.mem_toList.2 hy0, rfl⟩, fun x => ?_⟩
  show (if M x y0 = true then true else false) = M x y
  rw [hcol]; cases M x y0 <;> rfl

theorem rank_tr {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) :
    realRank (fun y x => M x y) = realRank M := by
  show (bm (fun y x => M x y)).rank = (bm M).rank
  have : bm (fun y x => M x y) = (bm M).transpose := by ext y x; rfl
  rw [this, Matrix.rank_transpose]

end LC41

theorem solution {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) :
    ((Set.range M).ncard ≤ 2 ^ DetCCHard.realRank M ∧
      (Set.range fun y x => M x y).ncard ≤ 2 ^ DetCCHard.realRank M ∧
      DetCCHard.Dcost M ≤ DetCCHard.realRank M + 1) ∧
    (∀ s : ℕ, 1 ≤ s → DetCCHard.Dcost M ≤ s → DetCCHard.realRank M ≤ 2 ^ (s - 1)) ∧
    ((∀ q : ℕ, 1 ≤ q → q ≤ DetCCHard.realRank M →
      ∃ (f : Fin q → X) (g : Fin q → Y), Function.Injective f ∧ Function.Injective g ∧
        (Matrix.of fun i j => if M (f i) (g j) then (1 : ℝ) else 0).det ≠ 0) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ N : Fin (2 ^ k) → Fin (2 ^ k) → Bool,
        (Matrix.of fun i j => if N i j then (1 : ℝ) else 0).det ≠ 0 →
          DetCCHard.Dcost N = k + 1)) ∧
    (∀ d : ℕ, 2 ≤ d → d ≤ DetCCHard.Dcost M →
      2 ^ (d - 2) < Fintype.card X ∧ 2 ^ (d - 2) < Fintype.card Y) := by
  classical
  have hcols : (Finset.univ.image (fun (y : Y) (x : X) => M x y)).card
      ≤ 2 ^ DetCCHard.realRank M := LC41.cols_le M _ (le_refl _)
  have hrows : (Finset.univ.image M).card ≤ 2 ^ DetCCHard.realRank M := by
    have := LC41.cols_le (fun y x => M x y) (DetCCHard.realRank M) (le_of_eq (LC41.rank_tr M))
    exact this
  refine ⟨⟨?_, ?_, ?_⟩, fun s hs hD => LC41.rank_of_cost M s hs hD, ⟨?_, ?_⟩, ?_⟩
  · have : Set.range M = ↑(Finset.univ.image M) := by simp
    rw [this, Set.ncard_coe_finset]; exact hrows
  · have : (Set.range fun y x => M x y) = ↑(Finset.univ.image (fun (y : Y) (x : X) => M x y)) := by
      simp
    rw [this, Set.ncard_coe_finset]; exact hcols
  · by_cases hX : Nonempty X
    · have hrep : ∀ x, M (Function.invFun M (M x)) = M x := fun x => Function.invFun_eq ⟨x, rfl⟩
      refine LC41.rowsCost M _ (Finset.univ.image (fun x => Function.invFun M (M x))) ?_
        (fun x => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ x), (hrep x).symm⟩)
      have : Finset.univ.image (fun x => Function.invFun M (M x))
          = (Finset.univ.image M).image (Function.invFun M) := by
        rw [Finset.image_image]; rfl
      rw [this]
      exact le_trans Finset.card_image_le hrows
    · rw [not_nonempty_iff] at hX
      exact le_trans (Nat.sInf_le ⟨DetCCHard.Protocol.leaf false, le_refl _,
        fun x => isEmptyElim x⟩) (Nat.zero_le _)
  · intro q _ hq
    exact LC41.minor (LC41.bm M) q hq
  · intro k hk N hdet
    have hrank : DetCCHard.realRank N = 2 ^ k := by
      have := Matrix.rank_of_det_ne_zero hdet
      rw [Fintype.card_fin] at this
      exact this
    apply le_antisymm
    · exact LC41.rowsCost N k Finset.univ (by simp) (fun x => ⟨x, Finset.mem_univ x, rfl⟩)
    · by_contra hlt
      rw [not_le] at hlt
      have h1 := LC41.rank_of_cost N (max 1 (DetCCHard.Dcost N)) (le_max_left _ _) (le_max_right _ _)
      rw [hrank] at h1
      have h2 : k ≤ max 1 (DetCCHard.Dcost N) - 1 :=
        (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
      have h3 : max 1 (DetCCHard.Dcost N) ≤ k := by
        apply max_le hk; omega
      omega
  · intro d hd2 hdD
    constructor
    · by_contra hle
      rw [not_lt] at hle
      have := LC41.rowsCost M (d - 2) Finset.univ (by simpa using hle)
        (fun x => ⟨x, Finset.mem_univ x, rfl⟩)
      omega
    · by_contra hle
      rw [not_lt] at hle
      have := LC41.colsCost M (d - 2) Finset.univ (by simpa using hle)
        (fun y => ⟨y, Finset.mem_univ y, fun _ => rfl⟩)
      omega
