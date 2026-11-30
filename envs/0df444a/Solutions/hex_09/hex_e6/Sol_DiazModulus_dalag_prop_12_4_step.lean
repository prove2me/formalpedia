-- Prove2me | solution 1 for DiazModulus.dalag_prop_12_4_step
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-11-30T06:50:05.368168+00:00
-- url     : https://prove2.me/submissions/fa0a36df-3042-4d5d-aa02-2420cf520e43

import Mathlib
import Definitions.hex_38.hex_06.Def_DiazModulus
import Theorems.hex_cc.hex_95.Thm_DiazModulus_matrix_exists_rank_normal_form

open Complex ComplexConjugate

/-! # DALAG Proposition 12.4, the induction step

`x₁, …, x_{n+1} ∈ K` with `x_{n+1}` outside `ℰₙ = k x₁ + ⋯ + k xₙ`, `ℰ_m = k x₁ + ⋯ + k x_m`. Given the block form of
Proposition 12.4 for every matrix over `ℰₙ` (with `x₁, …, xₙ`), every matrix over `ℰ_{n+1}` has it (with
`x₁, …, x_{n+1}`). The block form is written with a level function: rows and columns of `P M Q` are numbered from
`0`, and `β p` is the `0`-based index of the block containing row and column `p` (the same cut points on rows and
columns). Monotone `β` with values at most `n + 1`, and `β p < n + 1` only for `p` below both sizes, describe the
`n + 1` square blocks and the last block. A diagonal entry of a square block of level `b` lies in `ℰ_{n+1−b}` and
not in `ℰ_{n−b}`; every other entry lies in `ℰ_{n−min}`, `min` the smaller level. With truncated subtraction this
one clause gives the other entries of the square blocks, the off-diagonal blocks, and the zero corner (level
`n + 1` on both sides: `ℰ₀ = 0`).

As printed: write `M = x_{n+1} A + N` with `A` over `k` and `N` over `ℰₙ`; take `P₀`, `Q₀` over `k` with
`P₀ A Q₀ = (I_r 0; 0 0)`. Then `P₀ M Q₀ = (M₁₁ N₁; N₂ M')` where the diagonal of `M₁₁` is `x_{n+1}` plus an
element of `ℰₙ`, hence not in `ℰₙ`, and everything else is over `ℰₙ`. The hypothesis on `M'` gives `P'`, `Q'`;
conjugating by `diag(I, P')` and `diag(I, Q')` keeps `M₁₁`, keeps `N₁ Q'` and `P' N₂` over `ℰₙ`, and puts `M'` in
block form. The levels for `M` are `0` on the indices below `r` and `β' + 1` from `r` on. -/

namespace RC12_Q1
open DiazModulus

/-- `ℰ_m` for `x` and for `x ∘ Fin.castSucc` agree when `m ≤ n`. -/
theorem image_castSucc {K : Type*} {n : ℕ} (x : Fin (n + 1) → K) {m : ℕ} (hm : m ≤ n) :
    x '' {l : Fin (n + 1) | l.val < m} = (x ∘ Fin.castSucc) '' {l : Fin n | l.val < m} := by
  ext z
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨⟨l.val, by have h : l.val < m := hl; omega⟩, hl, by simp [Fin.castSucc]⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨Fin.castSucc l, hl, rfl⟩

theorem range_eq_insert {K : Type*} {n : ℕ} (x : Fin (n + 1) → K) :
    Set.range x = insert (x (Fin.last n)) (Set.range (x ∘ Fin.castSucc)) := by
  ext z
  constructor
  · rintro ⟨l, rfl⟩
    induction l using Fin.lastCases with
    | last => exact Set.mem_insert _ _
    | cast l => exact Set.mem_insert_of_mem _ ⟨l, rfl⟩
  · rintro (rfl | ⟨l, rfl⟩)
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem mul_left_mem (F : Submodule k K) {a b c : Type*} [Fintype b]
    (P : Matrix a b k) (M : Matrix b c K) (hM : ∀ i j, M i j ∈ F) :
    ∀ i j, (P.map (algebraMap k K) * M) i j ∈ F := fun i j => by
  simp only [Matrix.mul_apply, Matrix.map_apply, ← Algebra.smul_def]
  exact F.sum_mem fun l _ => F.smul_mem _ (hM l j)

theorem mul_right_mem (F : Submodule k K) {a b c : Type*} [Fintype b]
    (M : Matrix a b K) (Q : Matrix b c k) (hM : ∀ i j, M i j ∈ F) :
    ∀ i j, (M * Q.map (algebraMap k K)) i j ∈ F := fun i j => by
  simp only [Matrix.mul_apply, Matrix.map_apply, mul_comm (M i _), ← Algebra.smul_def]
  exact F.sum_mem fun l _ => F.smul_mem _ (hM i l)


end RC12_Q1

open DiazModulus RC12_Q1 in
theorem solution {k K : Type*} [Field k] [Field K] [Algebra k K] {n : ℕ}
    (x : Fin (n + 1) → K) (hx : x (Fin.last n) ∉ Submodule.span k (Set.range (x ∘ Fin.castSucc)))
    (ih : ∀ (s t : ℕ) (D : Matrix (Fin s) (Fin t) K),
      (∀ i j, D i j ∈ Submodule.span k (Set.range (x ∘ Fin.castSucc))) →
      ∃ (β : ℕ → ℕ) (P : Matrix (Fin s) (Fin s) k) (Q : Matrix (Fin t) (Fin t) k),
        Monotone β ∧ (∀ p, β p ≤ n) ∧ (∀ p, β p < n → p < s ∧ p < t) ∧
        IsUnit P.det ∧ IsUnit Q.det ∧
        ∀ (i : Fin s) (j : Fin t),
          (i.val = j.val → β i.val < n →
            (P.map (algebraMap k K) * D * Q.map (algebraMap k K)) i j ∈
              Submodule.span k ((x ∘ Fin.castSucc) '' {l | l.val < n - β i.val}) ∧
            (P.map (algebraMap k K) * D * Q.map (algebraMap k K)) i j ∉
              Submodule.span k ((x ∘ Fin.castSucc) '' {l | l.val < n - β i.val - 1})) ∧
          (¬ (i.val = j.val ∧ β i.val < n) →
            (P.map (algebraMap k K) * D * Q.map (algebraMap k K)) i j ∈
              Submodule.span k ((x ∘ Fin.castSucc) '' {l | l.val < n - 1 - min (β i.val) (β j.val)})))
    {s t : ℕ} (M : Matrix (Fin s) (Fin t) K) (hM : ∀ i j, M i j ∈ Submodule.span k (Set.range x)) :
    ∃ (β : ℕ → ℕ) (P : Matrix (Fin s) (Fin s) k) (Q : Matrix (Fin t) (Fin t) k),
      Monotone β ∧ (∀ p, β p ≤ n + 1) ∧ (∀ p, β p < n + 1 → p < s ∧ p < t) ∧
      IsUnit P.det ∧ IsUnit Q.det ∧
      ∀ (i : Fin s) (j : Fin t),
        (i.val = j.val → β i.val < n + 1 →
          (P.map (algebraMap k K) * M * Q.map (algebraMap k K)) i j ∈
            Submodule.span k (x '' {l | l.val < n + 1 - β i.val}) ∧
          (P.map (algebraMap k K) * M * Q.map (algebraMap k K)) i j ∉
            Submodule.span k (x '' {l | l.val < n + 1 - β i.val - 1})) ∧
        (¬ (i.val = j.val ∧ β i.val < n + 1) →
          (P.map (algebraMap k K) * M * Q.map (algebraMap k K)) i j ∈
            Submodule.span k (x '' {l | l.val < n + 1 - 1 - min (β i.val) (β j.val)})) := by
  classical
  set F := Submodule.span k (Set.range (x ∘ Fin.castSucc)) with hFdef
  set G := Submodule.span k (Set.range x) with hGdef
  set y := x (Fin.last n) with hydef
  set ι := algebraMap k K with hι
  -- ℰ_n = F and ℰ_{n+1} = G
  have hEn : Submodule.span k (x '' {l : Fin (n + 1) | l.val < n}) = F := by
    rw [image_castSucc x le_rfl, hFdef]
    congr 1
    ext z
    simp
  have hEn1 : Submodule.span k (x '' {l : Fin (n + 1) | l.val < n + 1}) = G := by
    rw [hGdef]
    congr 1
    ext z
    simp [Fin.is_le]
  -- step 1: M = y • A + (entries in F)
  have hdec : ∀ i j, ∃ c : k, M i j - y * ι c ∈ F := by
    intro i j
    have h := hM i j
    rw [hGdef, range_eq_insert x] at h
    obtain ⟨c, z, hz, hcz⟩ := Submodule.mem_span_insert.1 h
    refine ⟨c, ?_⟩
    rw [hcz, Algebra.smul_def, hydef, hι]
    convert hz using 1
    ring
  choose A hA using hdec
  -- step 2: normal form of A (D4 lines 61–76)
  obtain ⟨r₀, P₀, Q₀, hr₀s, hr₀t, hP₀, hQ₀, hN⟩ :=
    DiazModulus.matrix_exists_rank_normal_form (Matrix.of A)
  obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le hr₀s
  obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le hr₀t
  set Mt := P₀.map ι * M * Q₀.map ι with hMt
  have hMt_mem : ∀ i j, Mt i j - y * (if i.val = j.val ∧ i.val < r₀ then 1 else 0) ∈ F := by
    have h1 : ∀ i j, (M - y • (Matrix.of A).map ι) i j ∈ F := fun i j => by
      simpa [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using hA i j
    have h3 : P₀.map ι * (M - y • (Matrix.of A).map ι) * Q₀.map ι =
        Mt - y • (P₀ * Matrix.of A * Q₀).map ι := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.map_mul, hMt]
    intro i j
    have h4 := mul_right_mem F _ Q₀ (mul_left_mem F P₀ _ h1) i j
    rw [h3, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, hN, smul_eq_mul] at h4
    simpa [apply_ite ι] using h4
  have hMtG : ∀ i j, Mt i j ∈ G := mul_right_mem G _ Q₀ (mul_left_mem G P₀ M hM)
  -- step 3: blocks (D4 lines 93–111)
  let es : Fin r₀ ⊕ Fin s' ≃ Fin (r₀ + s') := finSumFinEquiv
  let et : Fin r₀ ⊕ Fin t' ≃ Fin (r₀ + t') := finSumFinEquiv
  let Mt' := Mt.submatrix es et
  have hD₁ : ∀ i j, Mt'.toBlocks₂₂ i j ∈ F := fun i j => by
    simpa [Mt', es, et, Matrix.toBlocks₂₂] using hMt_mem (Fin.natAdd r₀ i) (Fin.natAdd r₀ j)
  have hB₀ : ∀ i j, Mt'.toBlocks₁₂ i j ∈ F := fun i j => by
    have := hMt_mem (Fin.castAdd s' i) (Fin.natAdd r₀ j)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    rw [if_neg (by omega), mul_zero, sub_zero] at this
    simpa [Mt', es, et, Matrix.toBlocks₁₂] using this
  have hC₀ : ∀ i j, Mt'.toBlocks₂₁ i j ∈ F := fun i j => by
    have := hMt_mem (Fin.natAdd r₀ i) (Fin.castAdd t' j)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    rw [if_neg (by omega), mul_zero, sub_zero] at this
    simpa [Mt', es, et, Matrix.toBlocks₂₁] using this
  have hA₀ : ∀ a b : Fin r₀, Mt'.toBlocks₁₁ a b - y * (if a = b then 1 else 0) ∈ F := fun a b => by
    have := hMt_mem (Fin.castAdd s' a) (Fin.castAdd t' b)
    simp only [Fin.val_castAdd, a.isLt, and_true] at this
    simpa [Mt', es, et, Matrix.toBlocks₁₁, Fin.ext_iff] using this
  -- step 4: the induction hypothesis for M′ and the block identity (D4 lines 112–128)
  obtain ⟨β', P', Q', hβ'mono, hβ'le, hβ'lt, hP', hQ', hβ'⟩ := ih s' t' Mt'.toBlocks₂₂ hD₁
  let Ph : Matrix (Fin (r₀ + s')) (Fin (r₀ + s')) k := Matrix.reindex es es (Matrix.fromBlocks 1 0 0 P')
  let Qh : Matrix (Fin (r₀ + t')) (Fin (r₀ + t')) k := Matrix.reindex et et (Matrix.fromBlocks 1 0 0 Q')
  have key : ((Ph * P₀).map ι * M * (Q₀ * Qh).map ι).submatrix es et =
      Matrix.fromBlocks Mt'.toBlocks₁₁ (Mt'.toBlocks₁₂ * Q'.map ι) (P'.map ι * Mt'.toBlocks₂₁)
        (P'.map ι * Mt'.toBlocks₂₂ * Q'.map ι) := by
    have e1 : (Ph * P₀).map ι * M * (Q₀ * Qh).map ι = Ph.map ι * Mt * Qh.map ι := by
      simp only [Matrix.map_mul, hMt, Matrix.mul_assoc]
    rw [e1, ← Matrix.submatrix_mul_equiv _ _ _ et, ← Matrix.submatrix_mul_equiv _ _ _ es]
    have eP : (Ph.map ι).submatrix es es = Matrix.fromBlocks 1 0 0 (P'.map ι) := by
      ext (u | u) (v | v) <;> simp [Ph, Matrix.one_apply, apply_ite ι]
    have eQ : (Qh.map ι).submatrix et et = Matrix.fromBlocks 1 0 0 (Q'.map ι) := by
      ext (u | u) (v | v) <;> simp [Qh, Matrix.one_apply, apply_ite ι]
    rw [eP, eQ, ← Matrix.fromBlocks_toBlocks (Mt.submatrix es et), Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp [Mt', Matrix.mul_assoc]
  set Gm := (Ph * P₀).map ι * M * (Q₀ * Qh).map ι with hGm
  have hGe : ∀ u v, Gm (es u) (et v) = Matrix.fromBlocks Mt'.toBlocks₁₁ (Mt'.toBlocks₁₂ * Q'.map ι)
      (P'.map ι * Mt'.toBlocks₂₁) (P'.map ι * Mt'.toBlocks₂₂ * Q'.map ι) u v := fun u v => by
    rw [← key]; rfl
  -- step 5: levels
  let β : ℕ → ℕ := fun p => if p < r₀ then 0 else β' (p - r₀) + 1
  have hβl : ∀ a : Fin r₀, β a.val = 0 := fun a => if_pos a.isLt
  have hβr : ∀ a : ℕ, β (r₀ + a) = β' a + 1 := fun a => by
    simp only [β]; rw [if_neg (by omega), Nat.add_sub_cancel_left]
  have hesl : ∀ a : Fin r₀, (es (Sum.inl a)).val = a.val := fun a => by simp [es]
  have hesr : ∀ a : Fin s', (es (Sum.inr a)).val = r₀ + a.val := fun a => by simp [es]
  have hetl : ∀ a : Fin r₀, (et (Sum.inl a)).val = a.val := fun a => by simp [et]
  have hetr : ∀ a : Fin t', (et (Sum.inr a)).val = r₀ + a.val := fun a => by simp [et]
  refine ⟨β, Ph * P₀, Q₀ * Qh, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    simp only [β]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact Nat.zero_le _
    · omega
    · exact Nat.succ_le_succ (hβ'mono (by omega))
  · intro p
    simp only [β]
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (hβ'le _)
  · intro p hp
    simp only [β] at hp
    split_ifs at hp with h1
    · omega
    · have := hβ'lt (p - r₀) (by omega)
      omega
  · rw [Matrix.det_mul]
    refine IsUnit.mul ?_ hP₀
    simpa [Ph, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁] using hP'
  · rw [Matrix.det_mul]
    refine IsUnit.mul hQ₀ ?_
    simpa [Qh, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁] using hQ'
  -- step 6: the entries, by quadrant
  intro i j
  obtain ⟨u, rfl⟩ := es.surjective i
  obtain ⟨v, rfl⟩ := et.surjective j
  rw [← hGm, hGe]
  rcases u with a | a <;> rcases v with b | b
  · -- top-left block: M₁₁, level 0
    rw [Matrix.fromBlocks_apply₁₁, hesl, hetl]
    simp only [hβl]
    have hab := hA₀ a b
    refine ⟨fun hval _ => ?_, fun hne => ?_⟩
    · have hab' : a = b := Fin.ext hval
      subst hab'
      rw [if_pos rfl, mul_one] at hab
      rw [Nat.sub_zero, hEn1, Nat.add_sub_cancel, hEn]
      refine ⟨?_, fun hF => hx ?_⟩
      · have := hMtG (Fin.castAdd s' a) (Fin.castAdd t' a)
        simpa [Mt', es, et, Matrix.toBlocks₁₁] using this
      · have := F.sub_mem hF hab
        rwa [sub_sub_cancel] at this
    · have hab' : a ≠ b := fun h => hne ⟨congrArg Fin.val h, by omega⟩
      simp only [if_neg hab', mul_zero, sub_zero] at hab
      rw [min_self, Nat.sub_zero, Nat.add_sub_cancel, hEn]
      exact hab
  · -- top-right block: N₁ Q′, levels 0 and ≥ 1
    rw [Matrix.fromBlocks_apply₁₂, hesl, hetr]
    simp only [hβl, hβr]
    refine ⟨fun hval _ => absurd hval (by have := a.isLt; omega), fun _ => ?_⟩
    rw [Nat.zero_min, Nat.sub_zero, Nat.add_sub_cancel, hEn]
    exact mul_right_mem F _ Q' hB₀ a b
  · -- bottom-left block: P′ N₂
    rw [Matrix.fromBlocks_apply₂₁, hesr, hetl]
    simp only [hβl, hβr]
    refine ⟨fun hval _ => absurd hval (by have := b.isLt; omega), fun _ => ?_⟩
    rw [Nat.min_zero, Nat.sub_zero, Nat.add_sub_cancel, hEn]
    exact mul_left_mem F P' _ hC₀ a b
  · -- bottom-right block: P′ M′ Q′, levels shifted by one
    rw [Matrix.fromBlocks_apply₂₂, hesr, hetr]
    simp only [hβr]
    obtain ⟨hdiag, hoff⟩ := hβ' a b
    refine ⟨fun hval hlt => ?_, fun hne => ?_⟩
    · have h1 : n + 1 - (β' a.val + 1) = n - β' a.val := by omega
      rw [h1, image_castSucc x (m := n - β' a.val) (by omega),
        image_castSucc x (m := n - β' a.val - 1) (by omega)]
      exact hdiag (by omega) (by omega)
    · have h1 : n + 1 - 1 - min (β' a.val + 1) (β' b.val + 1) = n - 1 - min (β' a.val) (β' b.val) := by
        omega
      rw [h1, image_castSucc x (m := n - 1 - min (β' a.val) (β' b.val)) (by omega)]
      exact hoff fun h => hne ⟨by rw [h.1], by have := h.2; omega⟩
