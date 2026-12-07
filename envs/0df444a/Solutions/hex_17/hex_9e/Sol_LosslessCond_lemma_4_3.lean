-- Prove2me | solution 1 for LosslessCond.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:05:24.190548+00:00
-- url     : https://prove2.me/submissions/27ed419e-c2e1-41e5-beed-7f23f03710a3

import Mathlib
import Definitions.hex_52.hex_3e.Def_DetCCHard_realRank
import Definitions.hex_5b.hex_eb.Def_LosslessCond_domainFamily
import Definitions.hex_e1.hex_85.Def_LosslessCond_B

set_option autoImplicit false

namespace LC42

open DetCCHard

/-- The real `0/1` matrix of a Boolean table. -/
noncomputable def bm {X Y : Type} (N : X → Y → Bool) : Matrix X Y ℝ :=
  Matrix.of fun x y => if N x y then (1 : ℝ) else 0

/-- The leaf condition: columns answering `b` on every row of `U`. -/
def Zs {X Y : Type} (M : X → Y → Bool) (b : Bool) (U : Set X) : Set Y :=
  {y | ∀ x ∈ U, M x y = b}

/-- `J - I` has independent rows when the index set has at least two elements. -/
theorem li_JI {ι : Type} [Fintype ι] [DecidableEq ι] (h2 : 2 ≤ Fintype.card ι) :
    LinearIndependent ℝ (Matrix.of fun (i j : ι) => if i = j then (0 : ℝ) else 1).row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hj : ∀ j, ∑ i, c i * (if i = j then (0 : ℝ) else 1) = 0 := by
    intro j
    have := congrFun hc j
    simpa [Matrix.row, Finset.sum_apply] using this
  have hS : ∀ j, c j = ∑ i, c i := by
    intro j
    have h1 : ∑ i, c i * (if i = j then (0 : ℝ) else 1) = ∑ i, c i - c j := by
      have : ∀ i, c i * (if i = j then (0 : ℝ) else 1) = c i - (if i = j then c i else 0) := by
        intro i; by_cases h : i = j <;> simp [h]
      simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have := hj j
    rw [h1] at this
    linarith
  have hsum : ∑ i, c i = (Fintype.card ι : ℝ) * ∑ i, c i := by
    conv_lhs => rw [Finset.sum_congr rfl (fun j _ => hS j)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h2
  have hS0 : ∑ i, c i = 0 := by
    by_contra hne
    have : (Fintype.card ι : ℝ) = 1 := by
      have h := hsum
      field_simp at h
      linarith
    linarith
  intro i
  rw [hS i, hS0]

/-- Part 1: at most `r` row requirements suffice. -/
theorem short {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) (r : ℕ) (hr : 1 ≤ r)
    (hrank : realRank M ≤ r) (b : Bool) (U : Set X) :
    ∃ U' : Finset X, ↑U' ⊆ U ∧ U'.card ≤ r ∧ Zs M b (U' : Set X) = Zs M b U := by
  classical
  have hex : ∃ n : ℕ, ∃ T : Finset X, T.card = n ∧ ↑T ⊆ U ∧ Zs M b (T : Set X) = Zs M b U := by
    refine ⟨_, (Set.toFinite U).toFinset, rfl, by simp, by simp⟩
  obtain ⟨T, hTn, hTU, hTZ⟩ := Nat.find_spec hex
  have hmin : ∀ T' : Finset X, ↑T' ⊆ U → Zs M b (T' : Set X) = Zs M b U → T.card ≤ T'.card := by
    intro T' h1 h2
    rw [hTn]
    exact Nat.find_min' hex ⟨T', rfl, h1, h2⟩
  refine ⟨T, hTU, ?_, hTZ⟩
  -- witnesses
  have hw : ∀ x ∈ T, ∃ y, M x y ≠ b ∧ ∀ x' ∈ T, x' ≠ x → M x' y = b := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hsub : (↑(T.erase x) : Set X) ⊆ U := fun z hz =>
      hTU (Finset.mem_coe.2 (Finset.mem_of_mem_erase (Finset.mem_coe.1 hz)))
    have hZ : Zs M b (↑(T.erase x) : Set X) = Zs M b U := by
      rw [← hTZ]
      ext y
      constructor
      · intro hy z hz
        by_cases hzx : z = x
        · subst hzx
          by_contra hne
          obtain ⟨x', hx', hne', hbad⟩ := hcon y hne
          exact hbad (hy x' (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne', hx'⟩)))
        · exact hy z (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hzx, Finset.mem_coe.1 hz⟩))
      · intro hy z hz
        exact hy z (Finset.mem_coe.2 (Finset.mem_of_mem_erase (Finset.mem_coe.1 hz)))
    have := hmin _ hsub hZ
    rw [Finset.card_erase_of_mem hx] at this
    have : 0 < T.card := Finset.card_pos.2 ⟨x, hx⟩
    omega
  choose w hw1 hw2 using hw
  set C : Matrix ↥T ↥T ℝ := (bm M).submatrix (Subtype.val : ↥T → X) (fun t => w t.1 t.2)
    with hC
  have hCr : C.rank ≤ r := le_trans (Matrix.rank_submatrix_le _ _ _) hrank
  have hcard : Fintype.card ↥T = T.card := by simp
  cases b with
  | false =>
    have hC1 : C = 1 := by
      ext t t'
      simp only [hC, Matrix.submatrix_apply, bm, Matrix.of_apply, Matrix.one_apply]
      by_cases h : t = t'
      · subst h
        have := hw1 t.1 t.2
        simp only [ne_eq, Bool.not_eq_false] at this
        simp [this]
      · have := hw2 t'.1 t'.2 t.1 t.2 (fun h' => h (Subtype.ext h'))
        simp [this, h]
    rw [hC1, Matrix.rank_one, hcard] at hCr
    exact hCr
  | true =>
    by_cases h2 : 2 ≤ T.card
    · have hCJ : C = Matrix.of fun (i j : ↥T) => if i = j then (0 : ℝ) else 1 := by
        ext t t'
        simp only [hC, Matrix.submatrix_apply, bm, Matrix.of_apply]
        by_cases h : t = t'
        · subst h
          have := hw1 t.1 t.2
          simp only [ne_eq, Bool.not_eq_true] at this
          simp [this]
        · have := hw2 t'.1 t'.2 t.1 t.2 (fun h' => h (Subtype.ext h'))
          simp [this, h]
      have hli := li_JI (ι := ↥T) (by rw [hcard]; exact h2)
      rw [← hCJ] at hli
      have := hli.rank_matrix
      rw [this, hcard] at hCr
      exact hCr
    · omega

/-- Number of rows of `T` answering one on column `y`. -/
def cnt {X Y : Type} (M : X → Y → Bool) (T : Finset X) (y : Y) : ℕ :=
  (T.filter (fun x => M x y = true)).card

theorem Zs_false {X Y : Type} (M : X → Y → Bool) (T : Finset X) :
    Zs M false (T : Set X) = {y | cnt M T y = 0} := by
  ext y
  simp only [Zs, cnt, Set.mem_setOf_eq, Finset.mem_coe, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  constructor
  · intro h x hx; simp [h x hx]
  · intro h x hx; simpa using h hx

theorem Zs_true {X Y : Type} (M : X → Y → Bool) (T : Finset X) :
    Zs M true (T : Set X) = {y | cnt M T y = T.card} := by
  ext y
  simp only [Zs, cnt, Set.mem_setOf_eq, Finset.mem_coe]
  rw [Finset.card_filter_eq_iff]

theorem cnt_real {X Y : Type} [Fintype X] (M : X → Y → Bool) (T : Finset X) (y : Y) :
    (cnt M T y : ℝ) = ∑ x ∈ T, (bm M).col y x := by
  unfold cnt
  rw [Finset.card_filter]
  push_cast
  rfl

/-- Sums over rows are determined by their values on basis columns. -/
theorem cnt_ext {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool)
    (b : Set (X → ℝ)) (hspan : Submodule.span ℝ b = Submodule.span ℝ (Set.range (bm M).col))
    (c : ↥b → Y) (hc : ∀ v : ↥b, (bm M).col (c v) = v.1) (T T' : Finset X)
    (h : ∀ v, cnt M T (c v) = cnt M T' (c v)) : ∀ y, cnt M T y = cnt M T' y := by
  classical
  intro y
  let φ : (X → ℝ) →ₗ[ℝ] ℝ :=
    (∑ x ∈ T, (LinearMap.proj x : (X → ℝ) →ₗ[ℝ] ℝ)) - ∑ x ∈ T', (LinearMap.proj x : (X → ℝ) →ₗ[ℝ] ℝ)
  have hφ : ∀ u : X → ℝ, φ u = ∑ x ∈ T, u x - ∑ x ∈ T', u x := by
    intro u
    simp [φ, LinearMap.sub_apply, LinearMap.sum_apply]
  have hker : Submodule.span ℝ b ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    intro v hv
    show φ v = 0
    have := h ⟨v, hv⟩
    have h1 := cnt_real M T (c ⟨v, hv⟩)
    have h2 := cnt_real M T' (c ⟨v, hv⟩)
    rw [hc] at h1 h2
    rw [hφ, ← h1, ← h2, this, sub_self]
  have hy : (bm M).col y ∈ LinearMap.ker φ :=
    hker (by rw [hspan]; exact Submodule.subset_span ⟨y, rfl⟩)
  have hy' : φ ((bm M).col y) = 0 := hy
  rw [hφ, ← cnt_real, ← cnt_real] at hy'
  have : (cnt M T y : ℝ) = cnt M T' y := by linarith
  exact_mod_cast this

/-- Part 2: the count of leaf conditions. -/
theorem count {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) (r : ℕ) (hr : 1 ≤ r)
    (hrank : realRank M ≤ r) :
    {p : Bool × Set Y | ∃ (b : Bool) (U : Set X), p = (b, Zs M b U)}.ncard
      ≤ 2 * (r + 1) ^ (r + 1) := by
  classical
  obtain ⟨bs, hbt, hspan, hli⟩ :=
    exists_linearIndependent (K := ℝ) (t := Set.range (bm M).col)
  haveI : Finite ↥bs := hli.finite
  haveI : Fintype ↥bs := Fintype.ofFinite _
  have hcard : Fintype.card ↥bs ≤ r := by
    have h := finrank_span_eq_card hli
    rw [Subtype.range_coe, hspan, ← Matrix.rank_eq_finrank_span_cols,
      ← Nat.card_eq_fintype_card] at h
    rw [← Nat.card_eq_fintype_card]
    exact le_of_eq_of_le h.symm hrank
  have hch : ∀ v : ↥bs, ∃ y, (bm M).col y = v.1 := fun v => hbt v.2
  choose c hc using hch
  let F : Bool × Fin (r + 1) × (↥bs → Fin (r + 1)) → Bool × Set Y := fun d =>
    (d.1, if h : ∃ T : Finset X, T.card = d.2.1.1 ∧ ∀ v, cnt M T (c v) = (d.2.2 v).1
      then Zs M d.1 (h.choose : Set X) else ∅)
  have hsub : {p : Bool × Set Y | ∃ (b : Bool) (U : Set X), p = (b, Zs M b U)}
      ⊆ Set.range F := by
    rintro _ ⟨b, U, rfl⟩
    obtain ⟨T, -, hTc, hTZ⟩ := short M r hr hrank b U
    have hcnt : ∀ y, cnt M T y < r + 1 := fun y =>
      lt_of_le_of_lt (Finset.card_filter_le _ _) (by omega)
    refine ⟨(b, ⟨T.card, by omega⟩, fun v => ⟨cnt M T (c v), hcnt _⟩), ?_⟩
    have hex : ∃ T' : Finset X, T'.card = T.card ∧ ∀ v, cnt M T' (c v) = cnt M T (c v) :=
      ⟨T, rfl, fun _ => rfl⟩
    show (b, if h : ∃ T' : Finset X, T'.card = T.card ∧ ∀ v, cnt M T' (c v) = cnt M T (c v)
      then Zs M b (h.choose : Set X) else ∅) = (b, Zs M b U)
    rw [dif_pos hex, ← hTZ]
    obtain ⟨h1, h2⟩ := hex.choose_spec
    have hall := cnt_ext M bs hspan c hc _ _ h2
    have hfun : cnt M hex.choose = cnt M T := funext hall
    congr 1
    cases b with
    | false => rw [Zs_false, Zs_false, hfun]
    | true => rw [Zs_true, Zs_true, hfun, h1]
  calc {p : Bool × Set Y | ∃ (b : Bool) (U : Set X), p = (b, Zs M b U)}.ncard
      ≤ (Set.range F).ncard := Set.ncard_le_ncard hsub (Set.finite_range F)
    _ ≤ Nat.card (Bool × Fin (r + 1) × (↥bs → Fin (r + 1))) := by
        rw [← Set.image_univ]
        refine le_trans (Set.ncard_image_le Set.finite_univ) ?_
        rw [Set.ncard_univ]
    _ = 2 * ((r + 1) * (r + 1) ^ Fintype.card ↥bs) := by
        rw [Nat.card_eq_fintype_card]; simp
    _ ≤ 2 * (r + 1) ^ (r + 1) := by
        rw [pow_succ' (r + 1) r]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by omega) hcard))

end LC42

namespace LC43

open DetCCHard LosslessCond LC42

/-- Intersection/union formulas of depth `s` over leaf conditions. -/
def F {X Y : Type} (M : X → Y → Bool) : ℕ → Set (Set Y)
  | 0 => {Z | ∃ (b : Bool) (U : Set X), Z = Zs M b U}
  | s + 1 => (fun p : Set Y × Set Y => p.1 ∩ p.2) '' (F M s ×ˢ F M s)
      ∪ (fun p : Set Y × Set Y => p.1 ∪ p.2) '' (F M s ×ˢ F M s)

theorem bits_nonempty {X : Type} : ∀ {s : ℕ} (P : PartialProtocol X s), Nonempty P.BobBits := by
  intro s P
  induction P with
  | leaf b => exact ⟨()⟩
  | alice f p₀ p₁ ih0 ih1 =>
    obtain ⟨β0⟩ := ih0
    obtain ⟨β1⟩ := ih1
    exact ⟨(β0, β1)⟩
  | bob p₀ p₁ ih0 ih1 =>
    obtain ⟨β0⟩ := ih0
    obtain ⟨β1⟩ := ih1
    exact ⟨(false, β0, β1)⟩

theorem dom_mem {X Y : Type} (M : X → Y → Bool) : ∀ {s : ℕ} (P : PartialProtocol X s)
    (U : Set X), domain M P U ∈ F M s := by
  intro s P
  induction P with
  | leaf b =>
    intro U
    refine ⟨b, U, ?_⟩
    ext y
    constructor
    · rintro ⟨β, h⟩ x hx
      exact (h x hx).symm
    · intro h
      exact ⟨(), fun x hx => (h x hx).symm⟩
  | alice f p₀ p₁ ih0 ih1 =>
    intro U
    left
    refine ⟨(domain M p₀ (U ∩ {x | f x = false}), domain M p₁ (U ∩ {x | f x = true})),
      ⟨ih0 _, ih1 _⟩, ?_⟩
    ext y
    constructor
    · rintro ⟨⟨β0, h0⟩, ⟨β1, h1⟩⟩
      refine ⟨(β0, β1), fun x hx => ?_⟩
      show (if f x = true then p₁.run β1 x else p₀.run β0 x) = M x y
      by_cases hf : f x = true
      · rw [if_pos hf]; exact h1 x ⟨hx, hf⟩
      · rw [if_neg hf]; exact h0 x ⟨hx, by simpa using hf⟩
    · rintro ⟨β, h⟩
      refine ⟨⟨β.1, fun x hx => ?_⟩, ⟨β.2, fun x hx => ?_⟩⟩
      · have h' : (if f x = true then p₁.run β.2 x else p₀.run β.1 x) = M x y := h x hx.1
        have hf : ¬ f x = true := by simp [show f x = false from hx.2]
        rwa [if_neg hf] at h'
      · have h' : (if f x = true then p₁.run β.2 x else p₀.run β.1 x) = M x y := h x hx.1
        have hf : f x = true := hx.2
        rwa [if_pos hf] at h'
  | bob p₀ p₁ ih0 ih1 =>
    intro U
    right
    refine ⟨(domain M p₀ U, domain M p₁ U), ⟨ih0 _, ih1 _⟩, ?_⟩
    ext y
    constructor
    · rintro (⟨β0, h0⟩ | ⟨β1, h1⟩)
      · obtain ⟨β1⟩ := bits_nonempty p₁
        refine ⟨(false, β0, β1), fun x hx => ?_⟩
        show (if false = true then p₁.run β1 x else p₀.run β0 x) = M x y
        simpa using h0 x hx
      · obtain ⟨β0⟩ := bits_nonempty p₀
        refine ⟨(true, β0, β1), fun x hx => ?_⟩
        show (if true = true then p₁.run β1 x else p₀.run β0 x) = M x y
        simpa using h1 x hx
    · rintro ⟨β, h⟩
      have h' : ∀ x ∈ U, (if β.1 = true then p₁.run β.2.2 x else p₀.run β.2.1 x) = M x y := h
      by_cases hb : β.1 = true
      · right
        exact ⟨β.2.2, fun x hx => by have := h' x hx; rwa [if_pos hb] at this⟩
      · left
        exact ⟨β.2.1, fun x hx => by have := h' x hx; rwa [if_neg hb] at this⟩

theorem base_num (r : ℕ) : 2 * (r + 1) ^ (r + 1) ≤ 2 ^ (B r * 2 ^ 0 - 1) := by
  unfold B
  have h1 : r + 1 ≤ 2 ^ Nat.clog 2 (r + 1) := Nat.le_pow_clog (by norm_num) _
  have h2 : (r + 1) ^ (r + 1) ≤ (2 ^ Nat.clog 2 (r + 1)) ^ (r + 1) := Nat.pow_le_pow_left h1 _
  have h3 : ((r + 1) * Nat.clog 2 (r + 1) + 2) * 2 ^ 0 - 1
      = Nat.clog 2 (r + 1) * (r + 1) + 1 := by
    rw [pow_zero, mul_one, Nat.mul_comm]; omega
  rw [h3]
  rw [← pow_mul] at h2
  calc 2 * (r + 1) ^ (r + 1) ≤ 2 * 2 ^ (Nat.clog 2 (r + 1) * (r + 1)) := by omega
    _ = 2 ^ (Nat.clog 2 (r + 1) * (r + 1) + 1) := by rw [pow_succ]; ring

theorem step_num (b s n : ℕ) (hb : 1 ≤ b) (hn : n ≤ 2 ^ (b * 2 ^ s - 1)) :
    n * n + n * n ≤ 2 ^ (b * 2 ^ (s + 1) - 1) := by
  have h1 : n * n ≤ 2 ^ (b * 2 ^ s - 1) * 2 ^ (b * 2 ^ s - 1) := Nat.mul_le_mul hn hn
  have hpos : 1 ≤ b * 2 ^ s := Nat.mul_pos hb (by positivity)
  have e : b * 2 ^ (s + 1) = 2 * (b * 2 ^ s) := by rw [pow_succ]; ring
  have h2 : b * 2 ^ (s + 1) - 1 = (b * 2 ^ s - 1) + (b * 2 ^ s - 1) + 1 := by
    omega
  rw [h2, pow_succ, pow_add]
  omega

theorem Fcard {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) (r : ℕ) (hr : 1 ≤ r)
    (hrank : realRank M ≤ r) : ∀ s : ℕ, (F M s).ncard ≤ 2 ^ (B r * 2 ^ s - 1) := by
  intro s
  induction s with
  | zero =>
    refine le_trans ?_ (base_num r)
    refine le_trans ?_ (LC42.count M r hr hrank)
    have : F M 0 = Prod.snd '' {p : Bool × Set Y | ∃ (b : Bool) (U : Set X), p = (b, Zs M b U)} := by
      ext Z
      constructor
      · rintro ⟨b, U, rfl⟩
        exact ⟨(b, Zs M b U), ⟨b, U, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨b, U, rfl⟩, rfl⟩
        exact ⟨b, U, rfl⟩
    rw [this]
    exact Set.ncard_image_le (Set.toFinite _)
  | succ s ih =>
    have hB : 1 ≤ B r := by unfold B; omega
    refine le_trans ?_ (step_num (B r) s _ hB ih)
    show ((fun p : Set Y × Set Y => p.1 ∩ p.2) '' (F M s ×ˢ F M s)
      ∪ (fun p : Set Y × Set Y => p.1 ∪ p.2) '' (F M s ×ˢ F M s)).ncard ≤ _
    refine le_trans (Set.ncard_union_le _ _) (add_le_add ?_ ?_)
    · refine le_trans (Set.ncard_image_le (Set.toFinite _)) ?_
      rw [Set.ncard_prod]
    · refine le_trans (Set.ncard_image_le (Set.toFinite _)) ?_
      rw [Set.ncard_prod]

end LC43

open LosslessCond in
theorem solution {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) (r : ℕ) (hr : 1 ≤ r)
    (hrank : DetCCHard.realRank M ≤ r) (s : ℕ) :
    (domainFamily M s).ncard ≤ 2 ^ (B r * 2 ^ s - 1) := by
  refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (LC43.Fcard M r hr hrank s)
  rintro _ ⟨U, P, rfl⟩
  exact LC43.dom_mem M P U
