-- Prove2me | solution 1 for OptLindbladSim.proposition_4_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:16:57.137952+00:00
-- url     : https://prove2.me/submissions/07a85f16-e6d9-478c-a3ff-a8d2c5ac9393

import Definitions.hex_0d.hex_bb.Def_OptLindbladSim_GlobalTransducer
import Theorems.hex_66.hex_73.Thm_OptLindbladSim_lemma_3_1

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Matrix ComplexConjugate ComplexOrder

open OptLindbladSim
open LindbladQueryOptimal.Simulation

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace P41Aux

variable {AH AB ι : Type} [Fintype AH] [Fintype AB] [Fintype ι]
  [DecidableEq AH] [DecidableEq AB] [DecidableEq ι] {J m : ℕ}

/-- The basis vector of `H_{j+1} ⊕ K_j` with prefix `π` and local index `ℓ`. -/
def emb (j : Fin J) (π : Str J m) (hπ : ∀ r : Fin J, j ≤ r → π r = 0) :
    Loc AH AB ι m → Glob J m AH AB ι
  | .inl (e, x) => .inl (Function.update π j e, x)
  | .inr p => .inr ⟨j, ⟨π, hπ⟩, p⟩

lemma inBlock_emb (j : Fin J) (π : Str J m) (hπ : ∀ r : Fin J, j ≤ r → π r = 0)
    (ℓ : Loc AH AB ι m) : inBlock j (emb j π hπ ℓ) = true := by
  rcases ℓ with ⟨e, x⟩ | p
  · simp only [emb, inBlock, decide_eq_true_eq]
    intro r hr
    rw [Function.update_of_ne (ne_of_gt hr)]
    exact hπ r hr.le
  · simp [emb, inBlock]

lemma pre_emb (j : Fin J) (π : Str J m) (hπ : ∀ r : Fin J, j ≤ r → π r = 0)
    (ℓ : Loc AH AB ι m) : pre j (emb j π hπ ℓ) = π := by
  rcases ℓ with ⟨e, x⟩ | p
  · funext r
    simp only [emb, pre]
    split_ifs with h
    · rw [Function.update_of_ne (ne_of_lt h)]
    · exact (hπ r (not_lt.mp h)).symm
  · rfl

lemma loc_emb (j : Fin J) (π : Str J m) (hπ : ∀ r : Fin J, j ≤ r → π r = 0)
    (ℓ : Loc AH AB ι m) : loc j (emb j π hπ ℓ) = ℓ := by
  rcases ℓ with ⟨e, x⟩ | p
  · simp [emb, loc]
  · rfl

lemma pre_van (j : Fin J) (o : Glob J m AH AB ι) (h : inBlock j o = true) :
    ∀ r : Fin J, j ≤ r → pre j o r = 0 := by
  rcases o with ⟨w, x⟩ | ⟨k, w, p⟩
  · intro r hr
    simp [pre, not_lt.mpr hr]
  · simp only [inBlock, decide_eq_true_eq] at h
    subst h
    exact w.2

lemma emb_pre_loc (j : Fin J) (o : Glob J m AH AB ι) (h : inBlock j o = true) :
    emb j (pre j o) (pre_van j o h) (loc j o) = o := by
  rcases o with ⟨w, x⟩ | ⟨k, w, p⟩
  · simp only [inBlock, decide_eq_true_eq] at h
    simp only [emb, loc, pre]
    congr 1
    congr 1
    funext r
    by_cases hr : r = j
    · subst hr; simp
    · rw [Function.update_of_ne hr]
      split_ifs with h2
      · rfl
      · exact (h r (lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hr))).symm
  · simp only [inBlock, decide_eq_true_eq] at h
    subst h
    rfl

/-- Summing over a fibre of `(pre, loc)` on the block `H_{j+1} ⊕ K_j`. -/
lemma fiber_sum (j : Fin J) (π : Str J m) (hπ : ∀ r : Fin J, j ≤ r → π r = 0)
    (f : Glob J m AH AB ι → ℂ) :
    ∑ o, (if inBlock j o = true ∧ pre j o = π then f o else 0) =
      ∑ ℓ : Loc AH AB ι m, f (emb j π hπ ℓ) := by
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (loc j) (emb j π hπ)
  · intro a _; exact Finset.mem_univ _
  · intro ℓ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨inBlock_emb j π hπ ℓ, pre_emb j π hπ ℓ⟩
  · intro o ho
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
    obtain ⟨h1, h2⟩ := ho
    have := emb_pre_loc j o h1
    subst h2
    exact this
  · intro ℓ _
    exact loc_emb j π hπ ℓ
  · intro o ho
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
    obtain ⟨h1, h2⟩ := ho
    have := emb_pre_loc j o h1
    subst h2
    rw [this]

lemma eq_of_pre_loc (j : Fin J) (o i : Glob J m AH AB ι) (ho : inBlock j o = true)
    (hi : inBlock j i = true) (hp : pre j o = pre j i) (hl : loc j o = loc j i) : o = i := by
  rw [← emb_pre_loc j o ho, ← emb_pre_loc j i hi]
  have : ∀ (π π' : Str J m) (h : ∀ r : Fin J, j ≤ r → π r = 0)
      (h' : ∀ r : Fin J, j ≤ r → π' r = 0) (ℓ : Loc AH AB ι m), π = π' →
      emb j π h ℓ = emb j π' h' ℓ := by
    intro π π' h h' ℓ e; subst e; rfl
  rw [hl]
  exact this _ _ _ _ _ hp

lemma Gj_mul_apply_in {n : Type} (G : Op (Loc AH AB ι m)) (j : Fin J)
    (T : Matrix (Glob J m AH AB ι) n ℂ) (o : Glob J m AH AB ι) (y : n) (h : inBlock j o = true) :
    (Gj G j * T) o y = ∑ ℓ, G (loc j o) ℓ * T (emb j (pre j o) (pre_van j o h) ℓ) y := by
  rw [Matrix.mul_apply]
  have key : ∀ i, Gj G j o i * T i y =
      if inBlock j i = true ∧ pre j i = pre j o then G (loc j o) (loc j i) * T i y else 0 := by
    intro i
    simp only [Gj, Matrix.of_apply]
    by_cases hi : inBlock j i = true
    · rw [if_pos hi]
      by_cases hp : pre j i = pre j o
      · rw [if_pos ⟨h, hp.symm⟩, if_pos ⟨hi, hp⟩]
      · rw [if_neg (fun hh => hp hh.2.symm), if_neg (fun hh => hp hh.2), zero_mul]
    · have hne : o ≠ i := fun e => hi (e ▸ h)
      rw [if_neg hi, if_neg hne, if_neg (fun hh => hi hh.1), zero_mul]
  simp_rw [key]
  rw [fiber_sum j (pre j o) (pre_van j o h) (fun i => G (loc j o) (loc j i) * T i y)]
  simp only [loc_emb]

lemma Gj_mul_apply_out {n : Type} (G : Op (Loc AH AB ι m)) (j : Fin J)
    (T : Matrix (Glob J m AH AB ι) n ℂ) (o : Glob J m AH AB ι) (y : n) (h : inBlock j o = false) :
    (Gj G j * T) o y = T o y := by
  rw [Matrix.mul_apply]
  have key : ∀ i, Gj G j o i * T i y = if o = i then T i y else 0 := by
    intro i
    simp only [Gj, Matrix.of_apply]
    by_cases hi : inBlock j i = true
    · have hne : o ≠ i := fun e => by rw [e, hi] at h; exact Bool.noConfusion h
      rw [if_pos hi, if_neg (fun hh => by rw [hh.1] at h; exact Bool.noConfusion h), if_neg hne,
        zero_mul]
    · rw [if_neg hi]
      split_ifs <;> simp
  simp_rw [key]
  simp

lemma Gj_conjTranspose (G : Op (Loc AH AB ι m)) (j : Fin J) :
    (Gj G j)ᴴ = Gj Gᴴ j := by
  ext o i
  simp only [Matrix.conjTranspose_apply, Gj, Matrix.of_apply]
  by_cases ho : inBlock j o = true <;> by_cases hi : inBlock j i = true
  · rw [if_pos ho, if_pos hi]
    by_cases hp : pre j o = pre j i
    · rw [if_pos ⟨hi, hp.symm⟩, if_pos ⟨ho, hp⟩]
    · rw [if_neg (fun hh => hp hh.2.symm), if_neg (fun hh => hp hh.2), star_zero]
  · rw [if_pos ho, if_neg hi, if_neg (fun hh => hi hh.1), star_zero]
    have hne : o ≠ i := fun e => hi (e ▸ ho)
    rw [if_neg hne]
  · have hne : i ≠ o := fun e => ho (e ▸ hi)
    simp [ho, hi, hne]
  · rw [if_neg ho, if_neg hi]
    by_cases e : o = i
    · subst e; simp
    · rw [if_neg (Ne.symm e), if_neg e, star_zero]

lemma Gj_one (j : Fin J) : Gj (1 : Op (Loc AH AB ι m)) j = (1 : Op (Glob J m AH AB ι)) := by
  ext o i
  simp only [Gj, Matrix.of_apply, Matrix.one_apply]
  by_cases hi : inBlock j i = true
  · rw [if_pos hi]
    by_cases e : o = i
    · subst e
      simp [hi]
    · rw [if_neg e]
      split_ifs with h1 h2
      · exact absurd (eq_of_pre_loc j o i h1.1 hi h1.2 h2) e
      · rfl
      · rfl
  · rw [if_neg hi]

lemma Gj_mul (A B : Op (Loc AH AB ι m)) (j : Fin J) :
    Gj A j * Gj B j = Gj (A * B) j := by
  ext o i
  by_cases ho : inBlock j o = true
  · rw [Gj_mul_apply_in A j (Gj B j) o i ho]
    simp only [Gj, Matrix.of_apply, inBlock_emb, pre_emb, loc_emb, if_true, true_and]
    by_cases hi : inBlock j i = true
    · simp only [hi, if_true]
      by_cases hp : pre j o = pre j i
      · simp only [hp, if_true, ho, true_and]
        rfl
      · simp only [hp, if_false, mul_zero, Finset.sum_const_zero, ho, false_and]
        simp
    · simp only [hi, if_false, Bool.false_eq_true]
      rw [if_neg (show ¬ o = i from fun e => hi (e ▸ ho))]
      apply Finset.sum_eq_zero
      intro ℓ _
      rw [if_neg, mul_zero]
      intro e
      apply hi
      rw [← e]
      exact inBlock_emb j _ _ ℓ
  · have ho' : inBlock j o = false := by simpa using ho
    rw [Gj_mul_apply_out A j (Gj B j) o i ho']
    simp only [Gj, Matrix.of_apply, ho, false_and, if_false]
    simp

lemma Gj_unitary (G : Op (Loc AH AB ι m)) (hG : unitary G) (j : Fin J) :
    unitary (Gj G j) := by
  refine ⟨?_, ?_⟩
  · rw [Gj_conjTranspose, Gj_mul, hG.1, Gj_one]
  · rw [Gj_conjTranspose, Gj_mul, hG.2, Gj_one]

/-! ### The query `Q` -/

lemma Qmat_mul_apply_inl {n : Type} (Ωf : Fin J → Op (Priv AH AB ι m))
    (T : Matrix (Glob J m AH AB ι) n ℂ) (a : Pub J m ι) (y : n) :
    (Qmat Ωf * T) (.inl a) y = T (.inl a) y := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [Qmat]

lemma Qmat_mul_apply_inr {n : Type} (Ωf : Fin J → Op (Priv AH AB ι m))
    (T : Matrix (Glob J m AH AB ι) n ℂ) (k : Fin J) (w : {w : Str J m // ∀ r : Fin J, k ≤ r → w r = 0})
    (p : Priv AH AB ι m) (y : n) :
    (Qmat Ωf * T) (.inr ⟨k, w, p⟩) y = ∑ p', Ωf k p p' * T (.inr ⟨k, w, p'⟩) y := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Qmat, Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Fintype.sum_sigma, Finset.sum_eq_single k]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
    · simp
    · intro w' _ hw'
      apply Finset.sum_eq_zero
      intro p' _
      rw [if_neg, zero_mul]
      rintro ⟨-, h⟩
      exact hw' (Subtype.ext h.symm)
    · simp
  · intro k' _ hk'
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg, zero_mul]
    rintro ⟨h, -⟩
    exact hk' h.symm
  · simp

lemma Qmat_conjTranspose (Ωf : Fin J → Op (Priv AH AB ι m)) :
    (Qmat Ωf)ᴴ = Qmat (fun k => (Ωf k)ᴴ) := by
  ext o i
  rcases o with a | ⟨k, w, p⟩ <;> rcases i with b | ⟨k', w', p'⟩
  · simp only [Matrix.conjTranspose_apply, Qmat, Matrix.of_apply]
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]
  · simp [Matrix.conjTranspose_apply, Qmat]
  · simp [Matrix.conjTranspose_apply, Qmat]
  · simp only [Matrix.conjTranspose_apply, Qmat, Matrix.of_apply]
    by_cases h : k = k' ∧ w.1 = w'.1
    · obtain ⟨rfl, h2⟩ := h
      rw [if_pos ⟨rfl, h2.symm⟩, if_pos ⟨rfl, h2⟩]
    · rw [if_neg (fun hh => h ⟨hh.1.symm, hh.2.symm⟩), if_neg h, star_zero]

lemma Qmat_unitary (Ωf : Fin J → Op (Priv AH AB ι m)) (hΩ : ∀ k, unitary (Ωf k)) :
    unitary (Qmat (J := J) (AH := AH) (AB := AB) (ι := ι) (m := m) Ωf) := by
  have h1 : (Qmat (J := J) (AH := AH) (AB := AB) (ι := ι) (m := m) Ωf)ᴴ * Qmat Ωf = 1 := by
    rw [Qmat_conjTranspose]
    ext o i
    rcases o with a | ⟨k, w, p⟩
    · rw [Qmat_mul_apply_inl]
      rcases i with b | ⟨k', w', p'⟩
      · simp only [Qmat, Matrix.of_apply, Matrix.one_apply, Sum.inl.injEq]
      · simp [Qmat, Matrix.one_apply]
    · rw [Qmat_mul_apply_inr]
      rcases i with b | ⟨k', w', p''⟩
      · simp [Qmat, Matrix.one_apply]
      · simp only [Qmat, Matrix.of_apply]
        by_cases h : k = k' ∧ w.1 = w'.1
        · obtain ⟨rfl, h2⟩ := h
          have hw : w = w' := Subtype.ext h2
          subst hw
          simp only [true_and, if_true]
          have := congrFun (congrFun (hΩ k).1 p) p''
          rw [Matrix.mul_apply] at this
          rw [this, Matrix.one_apply, Matrix.one_apply]
          by_cases hp : p = p''
          · subst hp; simp
          · rw [if_neg hp, if_neg]
            intro hh
            simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at hh
            exact hp hh
        · simp only [if_neg h, mul_zero, Finset.sum_const_zero]
          rw [Matrix.one_apply, if_neg]
          intro hh
          simp only [Sum.inr.injEq, Sigma.mk.injEq] at hh
          obtain ⟨hk, hrest⟩ := hh
          subst hk
          simp only [heq_eq_eq, Prod.mk.injEq] at hrest
          exact h ⟨rfl, congrArg Subtype.val hrest.1⟩
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

lemma list_prod_unitary {n : Type} [Fintype n] [DecidableEq n] (l : List (Op n))
    (h : ∀ U ∈ l, unitary U) : unitary l.prod := by
  induction l with
  | nil => exact ⟨by simp, by simp⟩
  | cons U l ih =>
    rw [List.prod_cons]
    have hU := h U (List.mem_cons_self)
    have hl := ih (fun V hV => h V (List.mem_cons_of_mem _ hV))
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU.1, Matrix.one_mul,
        hl.1]
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc l.prod, hl.2,
        Matrix.one_mul, hU.2]

lemma omega_unitary (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι)) (hUHh : UH.IsHermitian)
    (hUH2 : UH * UH = 1) (hUB : unitary UB) : unitary (omega UH UB) := by
  have hH1 : UHᴴ * UH = 1 := by rw [hUHh.eq, hUH2]
  have hH2 : UH * UHᴴ = 1 := by rw [hUHh.eq, hUH2]
  refine ⟨?_, ?_⟩
  · simp only [omega, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.conjTranspose_conjTranspose, hH1, hUB.1, hUB.2, Matrix.fromBlocks_one]
  · simp only [omega, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.conjTranspose_conjTranspose, hH2, hUB.1, hUB.2, Matrix.fromBlocks_one]

/-! ### The product isometries -/

lemma Wpart_supp (Vf : Fin J → Matrix (Lab m × ι) ι ℂ) (n : ℕ) (w : Str J m) (x y : ι)
    (h : ∃ r : Fin J, n ≤ r.val ∧ w r ≠ 0) : Wpart Vf n (w, x) y = 0 := by
  induction n generalizing w x with
  | zero =>
    obtain ⟨r, -, hr⟩ := h
    simp only [Wpart, embed0]
    rw [if_neg]
    rintro ⟨h1, -⟩
    exact hr (by rw [h1]; rfl)
  | succ n ih =>
    simp only [Wpart]
    split_ifs with hn
    · rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro i _
      simp only [stepMat, Matrix.of_apply]
      rw [if_neg, zero_mul]
      rintro ⟨h1, h2⟩
      obtain ⟨r, hr1, hr2⟩ := h
      have hrn : r ≠ ⟨n, hn⟩ := by
        intro e; rw [e] at hr1; simp at hr1
      have := h2 r hrn
      rw [h1 r (by show n ≤ r.val; omega)] at this
      exact hr2 this
    · exact ih w x (by obtain ⟨r, hr1, hr2⟩ := h; exact ⟨r, by omega, hr2⟩)

lemma Wpart_update (Vf : Fin J → Matrix (Lab m × ι) ι ℂ) (n : ℕ) (hn : n < J)
    (π : Str J m) (hπ : ∀ r : Fin J, (⟨n, hn⟩ : Fin J) ≤ r → π r = 0) (e : Lab m) (x y : ι) :
    Wpart Vf n (Function.update π ⟨n, hn⟩ e, x) y = if e = 0 then Wpart Vf n (π, x) y else 0 := by
  by_cases he : e = 0
  · subst he
    rw [if_pos rfl]
    congr 2
    funext r
    by_cases hr : r = ⟨n, hn⟩
    · subst hr; simp [hπ _ le_rfl]
    · rw [Function.update_of_ne hr]
  · rw [if_neg he]
    apply Wpart_supp
    exact ⟨⟨n, hn⟩, le_rfl, by simp [he]⟩

lemma Wpart_succ_update (Vf : Fin J → Matrix (Lab m × ι) ι ℂ) (n : ℕ) (hn : n < J)
    (π : Str J m) (hπ : ∀ r : Fin J, (⟨n, hn⟩ : Fin J) ≤ r → π r = 0) (e : Lab m) (x y : ι) :
    Wpart Vf (n + 1) (Function.update π ⟨n, hn⟩ e, x) y =
      ∑ x', Vf ⟨n, hn⟩ (e, x) x' * Wpart Vf n (π, x') y := by
  simp only [Wpart, dif_pos hn]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single π]
  · apply Finset.sum_congr rfl
    intro x' _
    simp only [stepMat, Matrix.of_apply]
    rw [if_pos ⟨hπ, fun r hr => by rw [Function.update_of_ne hr]⟩, Function.update_self]
  · intro v _ hv
    apply Finset.sum_eq_zero
    intro x' _
    simp only [stepMat, Matrix.of_apply]
    rw [if_neg, zero_mul]
    rintro ⟨h1, h2⟩
    apply hv
    funext r
    by_cases hr : r = ⟨n, hn⟩
    · subst hr; rw [h1 _ le_rfl, hπ _ le_rfl]
    · have := h2 r hr
      rw [Function.update_of_ne hr] at this
      exact this.symm
  · simp

/-! ### The sweep of `G_0, …, G_{J-1}` -/

section Sweep

variable (G : Op (Loc AH AB ι m)) (Ωf : Fin J → Op (Priv AH AB ι m))
  (γf : Fin J → Matrix (Priv AH AB ι m) ι ℂ) (Vf : Fin J → Matrix (Lab m × ι) ι ℂ)

/-- The state after `G_{n-1} ⋯ G_0 Q`: public part `W_n ψ`, private parts `x_k` restored for
`k < n` and `Ω x_k` for `k ≥ n`. -/
def Tm (n : ℕ) : Matrix (Glob J m AH AB ι) ι ℂ :=
  Matrix.of fun o y => match o with
  | .inl a => Wpart Vf n a y
  | .inr q => if q.1.val < n then Gam γf Vf q y
      else ∑ p', Ωf q.1 q.2.2 p' * Gam γf Vf ⟨q.1, q.2.1, p'⟩ y

lemma claimA : Qmat (J := J) (AH := AH) (AB := AB) (ι := ι) (m := m) Ωf *
    (Matrix.fromRows embed0 (Gam γf Vf) : Matrix (Glob J m AH AB ι) ι ℂ) = Tm Ωf γf Vf 0 := by
  ext o y
  rcases o with a | ⟨k, w, p⟩
  · rw [Qmat_mul_apply_inl]
    simp [Tm, Wpart]
  · rw [Qmat_mul_apply_inr]
    simp [Tm]

lemma claimB (hloc : ∀ k : Fin J, G * Matrix.fromRows zeroE (Ωf k * γf k) =
      Matrix.fromRows (Vf k) (γf k)) (n : ℕ) (hn : n < J) :
    Gj G ⟨n, hn⟩ * Tm Ωf γf Vf n = Tm Ωf γf Vf (n + 1) := by
  ext o y
  by_cases hb : inBlock ⟨n, hn⟩ o = true
  · rw [Gj_mul_apply_in _ _ _ o y hb]
    have hπ := pre_van ⟨n, hn⟩ o hb
    set Wπ : Matrix ι ι ℂ := Matrix.of fun x y => Wpart Vf n (pre ⟨n, hn⟩ o, x) y with hWπ
    have hT : ∀ ℓ, Tm Ωf γf Vf n (emb ⟨n, hn⟩ (pre ⟨n, hn⟩ o) hπ ℓ) y =
        (Matrix.fromRows zeroE (Ωf ⟨n, hn⟩ * γf ⟨n, hn⟩) * Wπ) ℓ y := by
      intro ℓ
      rcases ℓ with ⟨e, x⟩ | q
      · simp only [emb, Tm, Matrix.of_apply]
        rw [Wpart_update Vf n hn _ hπ e x y, Matrix.mul_apply]
        simp only [Matrix.fromRows_apply_inl, zeroE, hWπ, Matrix.of_apply]
        by_cases he : e = 0
        · subst he; simp
        · simp [he]
      · simp only [emb, Tm, Matrix.of_apply, lt_irrefl, if_false, Gam, hWπ,
          Matrix.mul_apply, Matrix.fromRows_apply_inr, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro p' _
        apply Finset.sum_congr rfl; intro x _
        ring
    have e0 : ∑ ℓ, G (loc ⟨n, hn⟩ o) ℓ *
        Tm Ωf γf Vf n (emb ⟨n, hn⟩ (pre ⟨n, hn⟩ o) (pre_van ⟨n, hn⟩ o hb) ℓ) y =
        ∑ ℓ, G (loc ⟨n, hn⟩ o) ℓ *
        (Matrix.fromRows zeroE (Ωf ⟨n, hn⟩ * γf ⟨n, hn⟩) * Wπ) ℓ y := by
      apply Finset.sum_congr rfl
      intro ℓ _
      rw [← hT ℓ]
    rw [e0]
    have e1 : ∑ ℓ, G (loc ⟨n, hn⟩ o) ℓ *
        (Matrix.fromRows zeroE (Ωf ⟨n, hn⟩ * γf ⟨n, hn⟩) * Wπ) ℓ y =
        (G * ((Matrix.fromRows zeroE (Ωf ⟨n, hn⟩ * γf ⟨n, hn⟩) : Matrix (Loc AH AB ι m) ι ℂ) * Wπ))
          (loc ⟨n, hn⟩ o) y := by
      rw [Matrix.mul_apply]
    rw [e1, ← Matrix.mul_assoc]
    erw [hloc ⟨n, hn⟩]
    have e2 : Tm Ωf γf Vf (n + 1) o y =
        Tm Ωf γf Vf (n + 1) (emb ⟨n, hn⟩ (pre ⟨n, hn⟩ o) hπ (loc ⟨n, hn⟩ o)) y := by
      rw [emb_pre_loc _ o hb]
    rw [e2]
    generalize loc ⟨n, hn⟩ o = ℓ0
    rcases ℓ0 with ⟨e, x⟩ | q
    · simp only [emb, Tm, Matrix.of_apply]
      rw [Wpart_succ_update Vf n hn _ hπ e x y, Matrix.mul_apply]
      simp [hWπ]
    · simp only [emb, Tm, Matrix.of_apply, Nat.lt_succ_self, if_true, Gam,
        Matrix.mul_apply, hWπ, Matrix.fromRows_apply_inr]
  · have hb' : inBlock ⟨n, hn⟩ o = false := by simpa using hb
    rw [Gj_mul_apply_out _ _ _ o y hb']
    rcases o with ⟨w, x⟩ | ⟨k, w, q⟩
    · simp only [inBlock, decide_eq_true_eq, not_forall] at hb
      obtain ⟨r, hr, hw⟩ := hb
      simp only [Tm, Matrix.of_apply]
      rw [Wpart_supp Vf n w x y ⟨r, by simp [Fin.lt_def] at hr; omega, hw⟩,
        Wpart_supp Vf (n + 1) w x y ⟨r, by simp [Fin.lt_def] at hr; omega, hw⟩]
    · simp only [inBlock, decide_eq_true_eq] at hb
      have hk : k.val ≠ n := fun e => hb (Fin.ext e)
      simp only [Tm, Matrix.of_apply]
      by_cases h1 : k.val < n
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]

lemma claimC (hloc : ∀ k : Fin J, G * Matrix.fromRows zeroE (Ωf k * γf k) =
      Matrix.fromRows (Vf k) (γf k)) :
    ∀ n, n ≤ J → ((((List.finRange J).map (Gj G)).take n).reverse.prod :
      Op (Glob J m AH AB ι)) * Tm Ωf γf Vf 0 = Tm Ωf γf Vf n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have hnJ : n < J := by omega
    have hget : ((List.finRange J).map (Gj (J := J) G))[n]? = some (Gj G ⟨n, hnJ⟩) := by
      have hlen : n < ((List.finRange J).map (Gj (J := J) G)).length := by simp [hnJ]
      rw [List.getElem?_eq_getElem hlen, List.getElem_map, List.getElem_finRange]
      rfl
    rw [List.take_add_one, hget]
    simp only [Option.toList_some, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.prod_cons]
    rw [Matrix.mul_assoc, ih (by omega), claimB G Ωf γf Vf hloc n hnJ]

lemma claimD : Tm Ωf γf Vf J = Matrix.fromRows (Wpart Vf J) (Gam γf Vf) := by
  ext o y
  rcases o with a | ⟨k, w, p⟩
  · simp [Tm]
  · simp [Tm, k.isLt]

end Sweep

/-! ### Gram matrices -/

section Gram

variable (Ωf : Fin J → Op (Priv AH AB ι m))
  (γf : Fin J → Matrix (Priv AH AB ι m) ι ℂ) (Vf : Fin J → Matrix (Lab m × ι) ι ℂ)

/-- The private part of `Tm n`. -/
def Kn (n : ℕ) : Matrix (KIdx J m AH AB ι) ι ℂ :=
  Matrix.of fun q y => if q.1.val < n then Gam γf Vf q y
    else ∑ p', Ωf q.1 q.2.2 p' * Gam γf Vf ⟨q.1, q.2.1, p'⟩ y

lemma Tm_eq (n : ℕ) : Tm Ωf γf Vf n = Matrix.fromRows (Wpart Vf n) (Kn Ωf γf Vf n) := by
  ext o y
  rcases o with a | q
  · simp [Tm]
  · simp [Tm, Kn]

lemma fromRows_gram {a b n : Type} [Fintype a] [Fintype b] [Fintype n]
    (A : Matrix a n ℂ) (B : Matrix b n ℂ) :
    (Matrix.fromRows A B)ᴴ * Matrix.fromRows A B = Aᴴ * A + Bᴴ * B := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

lemma embed0_gram : (embed0 (J := J) (m := m) (ι := ι))ᴴ * (embed0 (J := J) (m := m) (ι := ι)) =
    (1 : Matrix ι ι ℂ) := by
  ext y y'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embed0, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : Str J m)]
  · by_cases h : y = y'
    · subst h; simp [Matrix.one_apply]
    · rw [Matrix.one_apply_ne h]
      apply Finset.sum_eq_zero
      intro x _
      by_cases hx : x = y
      · subst hx; simp [h]
      · simp [hx]
  · intro v _ hv; simp [hv]
  · simp

lemma unitary_inner {n : Type} [Fintype n] [DecidableEq n] (U : Op n) (hU : Uᴴ * U = 1)
    (g g' : n → ℂ) :
    ∑ p, star (∑ p', U p p' * g p') * (∑ p'', U p p'' * g' p'') = ∑ p, star (g p) * g' p := by
  have e1 : (∑ p, star (∑ p', U p p' * g p') * (∑ p'', U p p'' * g' p'')) =
      star (U *ᵥ g) ⬝ᵥ (U *ᵥ g') := rfl
  have e2 : ∑ p, star (g p) * g' p = star g ⬝ᵥ g' := rfl
  rw [e1, e2, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
    Matrix.vecMul_one]

lemma Kn_gram (hΩ : ∀ k, unitary (Ωf k)) (n : ℕ) :
    (Kn Ωf γf Vf n)ᴴ * Kn Ωf γf Vf n = (Gam γf Vf)ᴴ * Gam γf Vf := by
  ext y y'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Kn, Matrix.of_apply]
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hk : k.val < n
  · simp only [hk, if_true]
  · simp only [hk, if_false]
    exact unitary_inner (Ωf k) (hΩ k).1 (fun p' => Gam γf Vf ⟨k, w, p'⟩ y)
      (fun p' => Gam γf Vf ⟨k, w, p'⟩ y')

end Gram

lemma unitary_mul' {n : Type} [Fintype n] [DecidableEq n] (A B : Op n) (hA : unitary A)
    (hB : unitary B) : unitary (A * B) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA.1, Matrix.one_mul,
      hB.1]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, hB.2, Matrix.one_mul,
      hA.2]

lemma W_isom (G : Op (Loc AH AB ι m)) (Ωf : Fin J → Op (Priv AH AB ι m))
    (γf : Fin J → Matrix (Priv AH AB ι m) ι ℂ) (Vf : Fin J → Matrix (Lab m × ι) ι ℂ)
    (hloc : ∀ k : Fin J, G * Matrix.fromRows zeroE (Ωf k * γf k) =
      Matrix.fromRows (Vf k) (γf k))
    (hG : unitary G) (hΩ : ∀ k, unitary (Ωf k)) (n : ℕ) (hn : n ≤ J) :
    (Wpart Vf n)ᴴ * Wpart Vf n = 1 := by
  set P : Op (Glob J m AH AB ι) := (((List.finRange J).map (Gj G)).take n).reverse.prod with hPdef
  have hP : unitary P := by
    apply list_prod_unitary
    intro U hU
    rw [List.mem_reverse] at hU
    have := List.mem_of_mem_take hU
    rw [List.mem_map] at this
    obtain ⟨j, -, rfl⟩ := this
    exact Gj_unitary G hG j
  have hPQ : unitary (P * Qmat Ωf) := unitary_mul' _ _ hP (Qmat_unitary Ωf hΩ)
  have hT : Tm Ωf γf Vf n = (P * Qmat Ωf) *
      (Matrix.fromRows embed0 (Gam γf Vf) : Matrix (Glob J m AH AB ι) ι ℂ) := by
    rw [Matrix.mul_assoc, claimA, hPdef, claimC G Ωf γf Vf hloc n hn]
  have hg : (Tm Ωf γf Vf n)ᴴ * Tm Ωf γf Vf n =
      (Matrix.fromRows embed0 (Gam γf Vf) : Matrix (Glob J m AH AB ι) ι ℂ)ᴴ *
        (Matrix.fromRows embed0 (Gam γf Vf) : Matrix (Glob J m AH AB ι) ι ℂ) := by
    rw [hT, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (P * Qmat Ωf)ᴴ,
      hPQ.1, Matrix.one_mul]
  rw [Tm_eq, fromRows_gram, Kn_gram Ωf γf Vf hΩ, fromRows_gram, embed0_gram] at hg
  exact add_right_cancel hg

/-! ### The catalyst bound -/

/-- The block of `W_k` with prefix `w`, as an operator on `H_S`. -/
def Vb (Vf : Fin J → Matrix (Lab m × ι) ι ℂ) (k : Fin J) (w : Str J m) : Matrix ι ι ℂ :=
  Matrix.of fun x y => Wpart Vf k.val (w, x) y

lemma Gam_gram (γf : Fin J → Matrix (Priv AH AB ι m) ι ℂ) (Vf : Fin J → Matrix (Lab m × ι) ι ℂ) :
    (Gam γf Vf)ᴴ * Gam γf Vf = ∑ k : Fin J, ∑ w : {w : Str J m // ∀ r : Fin J, k ≤ r → w r = 0},
      (Vb Vf k w.1)ᴴ * ((γf k)ᴴ * γf k) * Vb Vf k w.1 := by
  have hblk : ∀ (k : Fin J) (w : {w : Str J m // ∀ r : Fin J, k ≤ r → w r = 0}),
      (Matrix.of fun p y => Gam γf Vf ⟨k, w, p⟩ y : Matrix (Priv AH AB ι m) ι ℂ) =
        γf k * Vb Vf k w.1 := by
    intro k w
    ext p y
    simp [Gam, Vb, Matrix.mul_apply]
  have e : ∀ (k : Fin J) (w : {w : Str J m // ∀ r : Fin J, k ≤ r → w r = 0}),
      (Vb Vf k w.1)ᴴ * ((γf k)ᴴ * γf k) * Vb Vf k w.1 =
        (Matrix.of fun p y => Gam γf Vf ⟨k, w, p⟩ y : Matrix (Priv AH AB ι m) ι ℂ)ᴴ *
          (Matrix.of fun p y => Gam γf Vf ⟨k, w, p⟩ y : Matrix (Priv AH AB ι m) ι ℂ) := by
    intro k w
    rw [hblk, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp_rw [e]
  ext y y'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.of_apply]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_prod_type]

lemma W_gram (Vf : Fin J → Matrix (Lab m × ι) ι ℂ) (k : Fin J) :
    (Wpart Vf k.val)ᴴ * Wpart Vf k.val =
      ∑ w : {w : Str J m // ∀ r : Fin J, k ≤ r → w r = 0}, (Vb Vf k w.1)ᴴ * Vb Vf k w.1 := by
  have h1 : (Wpart Vf k.val)ᴴ * Wpart Vf k.val = ∑ v : Str J m, (Vb Vf k v)ᴴ * Vb Vf k v := by
    ext y y'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, Vb,
      Matrix.of_apply, Fintype.sum_prod_type]
  rw [h1]
  classical
  rw [← Finset.sum_filter_of_ne (p := fun v : Str J m => ∀ r : Fin J, k ≤ r → v r = 0)]
  · rw [Finset.sum_subtype (p := fun v : Str J m => ∀ r : Fin J, k ≤ r → v r = 0)
      (Finset.univ.filter fun v : Str J m => ∀ r : Fin J, k ≤ r → v r = 0)
      (fun v => by simp) (fun v => (Vb Vf k v)ᴴ * Vb Vf k v)]
  · intro v _ hv
    by_contra hP
    apply hv
    push Not at hP
    obtain ⟨r, hr, hvr⟩ := hP
    have h0 : Vb Vf k v = 0 := by
      ext x y
      simp only [Vb, Matrix.of_apply, Matrix.zero_apply]
      exact Wpart_supp Vf k.val v x y ⟨r, hr, hvr⟩
    rw [h0, Matrix.conjTranspose_zero, Matrix.zero_mul]

end P41Aux

open P41Aux in
/-- Proposition 4.1 (One-query transducer for the full product), arXiv:2609.18757v2, p. 21: for
`J ≥ 1`, `δ = t/J`, `τ = αt` and every oracle pair satisfying (4)-(5), the transducer
`S = (G_{J−1} ⋯ G_0)Q` of (65), whose only oracle-dependent factor is the one controlled application
`Q = I ⊕ ⊕_j (I_{R<j} ⊗ Ω)` of `Ω` (64), is unitary, `S(ψ ⊕ Γψ) = W_Jψ ⊕ Γψ` (62) with `Γ` of (61),
and `Γ†Γ ⪯ τI` (63). -/
theorem solution {AH AB ι : Type} [Fintype AH] [Fintype AB] [Fintype ι]
    [DecidableEq AH] [DecidableEq AB] [DecidableEq ι] {m : ℕ} (J : ℕ) (hJ : 1 ≤ J)
    (oH : AH) (oB : AB) (t αH αB : ℝ) (ht : 0 ≤ t) (hαH : 0 < αH) (hαB : 0 < αB)
    (H : Op ι) (L : Fin m → Op ι) (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι))
    (hUH : IsHermBlockEnc oH αH UH H) (hUB : IsJumpEnc oB αB UB L) :
    unitary (Strans J oH oB (t / J) αH αB UH UB) ∧
    Strans J oH oB (t / J) αH αB UH UB *
        Matrix.fromRows embed0 (GammaT J oH oB (t / J) αH αB H L UH UB) =
      Matrix.fromRows (WJ J (t / J) H L) (GammaT J oH oB (t / J) αH αB H L UH UB) ∧
    (((alphaTot αH αB * t : ℝ) : ℂ) • (1 : Op ι) -
      (GammaT J oH oB (t / J) αH αB H L UH UB)ᴴ *
        GammaT J oH oB (t / J) αH αB H L UH UB).PosSemidef := by
  have hδ : 0 ≤ t / (J : ℝ) := div_nonneg ht (Nat.cast_nonneg J)
  obtain ⟨hGu, hrest⟩ := OptLindbladSim.lemma_3_1 (ι := ι) (m := m) oH oB (t / J) αH αB hδ hαH hαB
  obtain ⟨hloc1, hpsd1⟩ := hrest H L UH UB hUH hUB
  set G := Gmat (ι := ι) (m := m) oH oB (kappa (t / J) αH) (betaP (t / J) αB) with hGdef
  set Ωf : Fin J → Op (Priv AH AB ι m) := fun _ => omega UH UB with hΩdef
  set γf : Fin J → Matrix (Priv AH AB ι m) ι ℂ := fun _ => gammaMap oH oB (t / J) αH αB H L UH UB
    with hγdef
  set Vf : Fin J → Matrix (Lab m × ι) ι ℂ := fun _ => Wdel (t / J) H L with hVdef
  have hloc : ∀ k : Fin J, G * Matrix.fromRows zeroE (Ωf k * γf k) =
      Matrix.fromRows (Vf k) (γf k) := fun _ => hloc1
  have hΩ : ∀ k, unitary (Ωf k) := fun _ => omega_unitary UH UB hUH.1 hUH.2.1 hUB.1
  have hS : Strans J oH oB (t / J) αH αB UH UB =
      (((List.finRange J).map (Gj G)).reverse.prod) * Qmat Ωf := rfl
  have hΓ : GammaT J oH oB (t / J) αH αB H L UH UB = Gam γf Vf := rfl
  have hWJ : WJ J (t / J) H L = Wpart Vf J := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hS]
    refine unitary_mul' _ _ ?_ (Qmat_unitary Ωf hΩ)
    apply list_prod_unitary
    intro U hU
    rw [List.mem_reverse, List.mem_map] at hU
    obtain ⟨j, -, rfl⟩ := hU
    exact Gj_unitary G hGu j
  · have key : (((List.finRange J).map (Gj G)).reverse.prod * Qmat Ωf) *
        (Matrix.fromRows embed0 (Gam γf Vf) : Matrix (Glob J m AH AB ι) ι ℂ) =
        Matrix.fromRows (Wpart Vf J) (Gam γf Vf) := by
      rw [Matrix.mul_assoc, claimA Ωf γf Vf, ← claimD Ωf γf Vf]
      have := claimC G Ωf γf Vf hloc J le_rfl
      rw [List.take_of_length_le (by simp)] at this
      exact this
    exact key
  · rw [hΓ, Gam_gram]
    have hW : ∀ k : Fin J, (Wpart Vf k.val)ᴴ * Wpart Vf k.val = 1 :=
      fun k => W_isom G Ωf γf Vf hloc hGu hΩ k.val k.isLt.le
    have hJ0 : (J : ℝ) ≠ 0 := by exact_mod_cast (show J ≠ 0 by omega)
    have hsum : ((alphaTot αH αB * t : ℝ) : ℂ) • (1 : Op ι) =
        ∑ k : Fin J, ((alphaTot αH αB * (t / J) : ℝ) : ℂ) • ((Wpart Vf k.val)ᴴ * Wpart Vf k.val) := by
      simp only [hW, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      congr 1
      push_cast
      field_simp
    rw [hsum]
    simp_rw [W_gram]
    rw [← Finset.sum_sub_distrib]
    apply Matrix.posSemidef_sum
    intro k _
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    apply Matrix.posSemidef_sum
    intro w _
    have e : ((alphaTot αH αB * (t / J) : ℝ) : ℂ) • ((Vb Vf k w.1)ᴴ * Vb Vf k w.1) -
        (Vb Vf k w.1)ᴴ * ((γf k)ᴴ * γf k) * Vb Vf k w.1 =
        (Vb Vf k w.1)ᴴ * (((alphaTot αH αB * (t / J) : ℝ) : ℂ) • (1 : Op ι) -
          (γf k)ᴴ * γf k) * Vb Vf k w.1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [e]
    exact hpsd1.conjTranspose_mul_mul_same _
