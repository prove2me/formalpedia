-- Prove2me | solution 1 for ExplicitTensorBarrier694.Explicit.L34.block_rank
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:30:21.385682+00:00
-- url     : https://prove2.me/submissions/1f9aeaa7-4913-41ff-bafc-ced5557f607d

import Mathlib
import Definitions.hex_3c.hex_53.Def_ExplicitTensorBarrier694_Explicit_Construction
import Definitions.hex_c6.hex_62.Def_ExplicitTensorBarrier694_Explicit_PolynomialFamily


namespace L34Block

open Module

/-- A matrix has `rank` many linearly independent columns. -/
lemma exists_indep_cols {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq κ]
    (D : Matrix ρ κ ℂ) :
    ∃ Y : Finset κ, LinearIndependent ℂ (fun y : Y => D.col y) ∧ Y.card = D.rank := by
  obtain ⟨κ', a, ha, hsp, hli⟩ := exists_linearIndependent' ℂ D.col
  have : Finite κ' := Finite.of_injective a ha
  haveI : Fintype κ' := Fintype.ofFinite κ'
  classical
  refine ⟨Finset.univ.image a, ?_, ?_⟩
  · let eqv : κ' ≃ (Finset.univ.image a : Finset κ) :=
      { toFun := fun k => ⟨a k, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        invFun := fun y => (Finset.mem_image.1 y.2).choose
        left_inv := fun k => ha ((Finset.mem_image.1 (⟨a k, Finset.mem_image_of_mem _
          (Finset.mem_univ _)⟩ : (Finset.univ.image a : Finset κ)).2).choose_spec.2)
        right_inv := fun y => Subtype.ext (Finset.mem_image.1 y.2).choose_spec.2 }
    have : (fun y : (Finset.univ.image a : Finset κ) => D.col y) = (D.col ∘ a) ∘ eqv.symm := by
      funext y
      simp only [Function.comp_apply]
      congr 1
      exact ((Finset.mem_image.1 y.2).choose_spec.2).symm
    rw [this]
    exact hli.comp _ eqv.symm.injective
  · rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Matrix.rank_eq_finrank_span_cols,
      ← hsp, finrank_span_eq_card hli]

/-- The rank of a block upper triangular matrix is at least the sum of the ranks of its
diagonal blocks. -/
theorem blockTriangular_rank_ge {L : ℕ} {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin L × ρ) (Fin L × κ) ℂ)
    (hM : ∀ (j j' : Fin L) (x : ρ) (y : κ), j < j' → M (j', x) (j, y) = 0) :
    ∑ j : Fin L, (Matrix.of fun x y => M (j, x) (j, y)).rank ≤ M.rank := by
  classical
  choose Y hY hYc using fun j : Fin L => exists_indep_cols (Matrix.of fun x y => M (j, x) (j, y))
  let g : (Σ j : Fin L, (Y j : Finset κ)) → (Fin L × ρ → ℂ) := fun p => M.col (p.1, p.2.1)
  have hg : LinearIndependent ℂ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    -- show by downward induction on j that all coefficients in block j vanish
    have key : ∀ d : ℕ, ∀ j : Fin L, L - 1 - j.val = d → ∀ y : (Y j : Finset κ), c ⟨j, y⟩ = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro j hj
        have hbig : ∀ j' : Fin L, j < j' → ∀ y : (Y j' : Finset κ), c ⟨j', y⟩ = 0 := by
          intro j' hjj' y
          exact ih (L - 1 - j'.val) (by have := j'.2; have : j.val < j'.val := hjj'; omega) j' rfl y
        have hrow : ∀ x : ρ, ∑ y : (Y j : Finset κ), c ⟨j, y⟩ * M (j, x) (j, y.1) = 0 := by
          intro x
          have := congrFun hc (j, x)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, g,
            Matrix.col_apply] at this
          rw [Fintype.sum_sigma] at this
          rw [← this]
          symm
          rw [Finset.sum_eq_single j]
          · intro j' _ hj'
            rcases lt_or_gt_of_ne hj' with h | h
            · exact Finset.sum_eq_zero fun y _ => by rw [hM j' j x y.1 h, mul_zero]
            · exact Finset.sum_eq_zero fun y _ => by rw [hbig j' h y, zero_mul]
          · intro h; exact absurd (Finset.mem_univ j) h
        have hli := hY j
        rw [Fintype.linearIndependent_iff] at hli
        apply hli (fun y => c ⟨j, y⟩)
        funext x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
          Matrix.of_apply, Pi.zero_apply]
        exact hrow x
    intro p
    exact key _ p.1 rfl p.2
  have h1 := finrank_span_eq_card hg
  have h2 : Submodule.span ℂ (Set.range g) ≤ Submodule.span ℂ (Set.range M.col) := by
    apply Submodule.span_mono
    rintro _ ⟨p, rfl⟩
    exact ⟨(p.1, p.2.1), rfl⟩
  have h3 := Submodule.finrank_mono h2
  rw [h1, Fintype.card_sigma] at h3
  rw [Matrix.rank_eq_finrank_span_cols]
  refine le_trans (le_of_eq ?_) h3
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hYc j, Fintype.card_coe]

end L34Block

namespace L34BR

open ExplicitTensorBarrier694.Explicit

lemma entry_div {e : ℕ} (he : 0 < e) (j u : ℕ) (hu : u < e) : (j * e + u) / e = j := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ he, Nat.div_eq_of_lt hu, zero_add]

lemma entry_mod {e : ℕ} (j u : ℕ) (hu : u < e) : (j * e + u) % e = u := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]

/-- Off-diagonal entries of the restricted tensor vanish. -/
lemma S_offdiag (e m i : ℕ) (he : 2 ≤ e)
    (φ : Fin (2 * e - 1) → Fin (m * e ^ 2) → ℂ)
    (hφ : ∀ (l : Fin (2 * e - 1)) (a : Fin (m * e ^ 2)), i < a.val / e ^ 2 → φ l a = 0)
    (l : Fin (2 * e - 1)) (j j' u v : ℕ) (hu : u < e) (hv : v < e) (hjj : j < j')
    (b c : Fin (m * e ^ 2)) (hb : b.val = j * e + u) (hc : c.val = (j' + i) * e + v) :
    ∑ a, φ l a * blockTensor e m a b c = 0 := by
  have he0 : 0 < e := by omega
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : i < a.val / e ^ 2
  · rw [hφ l a ha, zero_mul]
  · have hcond : ¬ (c.val / e = a.val / e ^ 2 + b.val / e) := by
      rw [hb, hc, entry_div he0 _ _ hu, entry_div he0 _ _ hv]; omega
    simp [blockTensor, blockEntry, hcond]

/-- Diagonal entries of the restricted tensor are evaluations of the block polynomials. -/
lemma S_diag (e m i : ℕ) (he : 2 ≤ e)
    (φ : Fin (2 * e - 1) → Fin (m * e ^ 2) → ℂ)
    (hφ : ∀ (l : Fin (2 * e - 1)) (a : Fin (m * e ^ 2)), i < a.val / e ^ 2 → φ l a = 0)
    (l : Fin (2 * e - 1)) (j u v : ℕ) (hu : u < e) (hv : v < e)
    (b c : Fin (m * e ^ 2)) (hb : b.val = j * e + u) (hc : c.val = (j + i) * e + v) :
    ∑ a, φ l a * blockTensor e m a b c =
      (∑ a : Fin (m * e ^ 2), if a.val / e ^ 2 = i then
          Polynomial.C (φ l a) * Polynomial.X ^ (a.val % e ^ 2) else 0).eval
        ((2 : ℂ) ^ (u + v) * (2 : ℂ) ^ j) := by
  have he0 : 0 < e := by omega
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a.val / e ^ 2 = i
  · have hcond : c.val / e = a.val / e ^ 2 + b.val / e := by
      rw [hb, hc, entry_div he0 _ _ hu, entry_div he0 _ _ hv]; omega
    simp only [ha, if_true, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, blockTensor, blockEntry, a.2, b.2, c.2, hcond, and_self]
    rw [hb, hc, entry_div he0 _ _ hu, entry_mod _ _ hu, entry_mod _ _ hv]
    push_cast
    rw [← pow_add, ← pow_mul]
    congr 2
    ring
  · simp only [ha, if_false, Polynomial.eval_zero]
    by_cases hlt : i < a.val / e ^ 2
    · rw [hφ l a hlt, zero_mul]
    · have hcond : ¬ (c.val / e = a.val / e ^ 2 + b.val / e) := by
        rw [hb, hc, entry_div he0 _ _ hu, entry_div he0 _ _ hv]; omega
      simp [blockTensor, blockEntry, hcond]

end L34BR

open ExplicitTensorBarrier694.Explicit

theorem solution (e m : ℕ) (he : 2 ≤ e) (i : ℕ) (hi : i < m)
    (φ : Fin (2 * e - 1) → Fin (m * e ^ 2) → ℂ)
    (hφ : ∀ (l : Fin (2 * e - 1)) (a : Fin (m * e ^ 2)), i < a.val / e ^ 2 → φ l a = 0) :
    (∑ j ∈ Finset.range (m * e - i),
        (polynomialKoszul (fun l => ∑ a : Fin (m * e ^ 2),
          if a.val / e ^ 2 = i then
            Polynomial.C (φ l a) * Polynomial.X ^ (a.val % e ^ 2) else 0)
          ((2 : ℂ) ^ j)).rank) ≤
      (koszul (e - 1) (fun l b c => ∑ a, φ l a * blockTensor e m a b c :
        Tensor (2 * e - 1) (m * e ^ 2) (m * e ^ 2))).rank := by
  classical
  have he0 : 0 < e := by omega
  set L := m * e - i with hL
  set f : Fin (2 * e - 1) → Polynomial ℂ := fun l => ∑ a : Fin (m * e ^ 2),
    if a.val / e ^ 2 = i then Polynomial.C (φ l a) * Polynomial.X ^ (a.val % e ^ 2) else 0
    with hf
  set S : Tensor (2 * e - 1) (m * e ^ 2) (m * e ^ 2) :=
    fun l b c => ∑ a, φ l a * blockTensor e m a b c with hS
  have hrow : ∀ (j : Fin L) (v : Fin e), (j.val + i) * e + v.val < m * e ^ 2 := by
    intro j v
    have h1 : j.val + i + 1 ≤ m * e := by have := j.2; omega
    have := v.2
    calc (j.val + i) * e + v.val < (j.val + i) * e + e := by omega
      _ = (j.val + i + 1) * e := by ring
      _ ≤ (m * e) * e := Nat.mul_le_mul_right _ h1
      _ = m * e ^ 2 := by ring
  have hcol : ∀ (j : Fin L) (u : Fin e), j.val * e + u.val < m * e ^ 2 := by
    intro j u
    have h1 : j.val + 1 ≤ m * e := by have := j.2; omega
    have := u.2
    calc j.val * e + u.val < j.val * e + e := by omega
      _ = (j.val + 1) * e := by ring
      _ ≤ (m * e) * e := Nat.mul_le_mul_right _ h1
      _ = m * e ^ 2 := by ring
  let rmap : Fin L × (WedgeIndex (2 * e - 1) (e - 1 + 1) × Fin e) →
      WedgeIndex (2 * e - 1) (e - 1 + 1) × Fin (m * e ^ 2) :=
    fun p => (p.2.1, ⟨(p.1.val + i) * e + p.2.2.val, hrow p.1 p.2.2⟩)
  let cmap : Fin L × (WedgeIndex (2 * e - 1) (e - 1) × Fin e) →
      WedgeIndex (2 * e - 1) (e - 1) × Fin (m * e ^ 2) :=
    fun p => (p.2.1, ⟨p.1.val * e + p.2.2.val, hcol p.1 p.2.2⟩)
  let M := (koszul (e - 1) S).submatrix rmap cmap
  have hsub : M.rank ≤ (koszul (e - 1) S).rank := Matrix.rank_submatrix_le _ _ _
  have htri : ∀ (j j' : Fin L) (x : WedgeIndex (2 * e - 1) (e - 1 + 1) × Fin e)
      (y : WedgeIndex (2 * e - 1) (e - 1) × Fin e), j < j' → M (j', x) (j, y) = 0 := by
    intro j j' x y hjj
    simp only [M, Matrix.submatrix_apply, rmap, cmap, koszul]
    refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs
    · have h0 := L34BR.S_offdiag e m i he φ hφ l j.val j'.val y.2.val x.2.val y.2.2 x.2.2 hjj
        ⟨_, hcol j y.2⟩ ⟨_, hrow j' x.2⟩ rfl rfl
      rw [show S l ⟨j.val * e + y.2.val, hcol j y.2⟩ ⟨(j'.val + i) * e + x.2.val, hrow j' x.2⟩ = 0
        from h0, mul_zero]
    · rfl
  have hdiag : ∀ j : Fin L, (Matrix.of fun x y => M (j, x) (j, y)) =
      polynomialKoszul f ((2 : ℂ) ^ j.val) := by
    intro j
    ext x y
    simp only [Matrix.of_apply, M, Matrix.submatrix_apply, rmap, cmap, polynomialKoszul, koszul,
      polynomialTensor]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · have h0 := L34BR.S_diag e m i he φ hφ l j.val y.2.val x.2.val y.2.2 x.2.2
        ⟨_, hcol j y.2⟩ ⟨_, hrow j x.2⟩ rfl rfl
      rw [show S l ⟨j.val * e + y.2.val, hcol j y.2⟩ ⟨(j.val + i) * e + x.2.val, hrow j x.2⟩ = _
        from h0]
    · rfl
  have hmain := L34Block.blockTriangular_rank_ge M htri
  simp only [hdiag] at hmain
  rw [← Fin.sum_univ_eq_sum_range (fun j => (polynomialKoszul f ((2 : ℂ) ^ j)).rank)]
  exact hmain.trans hsub
