-- Prove2me | solution 1 for CatalyticMatching.General.Supplement.persistent_deficiency
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:39:02.034999+00:00
-- url     : https://prove2.me/submissions/ea44c16c-69b9-46a9-9ca0-1b2fb2726dc8

import Definitions.hex_b3.hex_dc.Def_CatalyticMatching_General_Supplement_MixedMatrix

namespace P2M_37ea7f3b

open Matrix

theorem rk1_mulVec {F : Type} [Field F] {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n F) (u : m → F) (v : n → F) (s : F) (x : n → F) :
    (M + s • vecMulVec u v) *ᵥ x = M *ᵥ x + (s * (v ⬝ᵥ x)) • u := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

theorem rank_eq_of_ker_eq {F : Type} [Field F] {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (M N : Matrix m n F) (h : LinearMap.ker M.mulVecLin = LinearMap.ker N.mulVecLin) :
    M.rank = N.rank := by
  unfold Matrix.rank
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  rw [h] at h1
  omega

theorem rk1_le {F : Type} [Field F] {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n F) (u : m → F) (v : n → F) (s : F) :
    (M + s • vecMulVec u v).rank ≤ M.rank + 1 := by
  unfold Matrix.rank
  have h : LinearMap.range (M + s • vecMulVec u v).mulVecLin ≤
      LinearMap.range M.mulVecLin ⊔ Submodule.span F {u} := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, rk1_mulVec]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  have h1 : Module.finrank F (Submodule.span F ({u} : Set (m → F))) ≤ 1 := by
    have := finrank_span_le_card (R := F) ({u} : Set (m → F))
    simpa using this
  have h2 := Submodule.finrank_mono h
  have h3 := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range M.mulVecLin)
    (Submodule.span F ({u} : Set (m → F)))
  omega

theorem rk1_const {F : Type} [Field F] {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n F) (u : m → F) (v : n → F) (s s' : F) (hs' : s' ≠ 0)
    (h : (M + s • vecMulVec u v).rank = M.rank + 1) :
    (M + s' • vecMulVec u v).rank = M.rank + 1 := by
  have hu : u ∉ LinearMap.range M.mulVecLin := by
    intro hu
    obtain ⟨y, hy⟩ := hu
    have hle : LinearMap.range (M + s • vecMulVec u v).mulVecLin ≤
        LinearMap.range M.mulVecLin := by
      rintro _ ⟨x, rfl⟩
      refine ⟨x + (s * (v ⬝ᵥ x)) • y, ?_⟩
      rw [map_add, map_smul, hy, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, rk1_mulVec]
    have := Submodule.finrank_mono hle
    unfold Matrix.rank at h
    omega
  have hs : s ≠ 0 := by
    rintro rfl
    simp at h
  have key : ∀ t : F, t ≠ 0 → ∀ x, x ∈ LinearMap.ker (M + t • vecMulVec u v).mulVecLin ↔
      (M *ᵥ x = 0 ∧ v ⬝ᵥ x = 0) := by
    intro t ht x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, rk1_mulVec]
    constructor
    · intro hx
      by_cases hvx : v ⬝ᵥ x = 0
      · rw [hvx, mul_zero, zero_smul, add_zero] at hx
        exact ⟨hx, hvx⟩
      · exfalso
        apply hu
        refine ⟨(-(t * (v ⬝ᵥ x))⁻¹) • x, ?_⟩
        rw [map_smul, Matrix.mulVecLin_apply]
        have hM : M *ᵥ x = -((t * (v ⬝ᵥ x)) • u) := eq_neg_of_add_eq_zero_left hx
        rw [hM, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ (mul_ne_zero ht hvx),
          one_smul]
    · rintro ⟨h1, h2⟩
      rw [h1, h2, mul_zero, zero_smul, add_zero]
  have hk : LinearMap.ker (M + s' • vecMulVec u v).mulVecLin =
      LinearMap.ker (M + s • vecMulVec u v).mulVecLin := by
    ext x
    rw [key s' hs' x, key s hs x]
  rw [rank_eq_of_ker_eq _ _ hk, h]


theorem sub_formula {F : Type} [Field F] {m n ι κ : Type} [Fintype m] [Fintype n]
    (M : Matrix m n F) (u : m → F) (v : n → F) (s : F) (f : ι → m) (g : κ → n) :
    (M + s • vecMulVec u v).submatrix f g = M.submatrix f g + s • vecMulVec (u ∘ f) (v ∘ g) := by
  ext x y
  simp [vecMulVec_apply]

theorem main {F : Type} [Field F] {m n ι κ : Type} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix m n F) (u : m → F) (v : n → F) (s s' : F) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (f : ι → m) (g : κ → n) (k : ℕ)
    (h0 : M.rank = k) (h1 : (M + s • vecMulVec u v).rank = k)
    (h2 : ((M + s • vecMulVec u v).submatrix f g).rank = k)
    (h3 : ¬ (M.submatrix f g).rank = k) :
    ((M + s' • vecMulVec u v).submatrix f g).rank = (M + s' • vecMulVec u v).rank := by
  rw [sub_formula] at h2 ⊢
  have e1 : (M.submatrix f g).rank ≤ M.rank := Matrix.rank_submatrix_le M f g
  have e2 := rk1_le (M.submatrix f g) (u ∘ f) (v ∘ g) s
  have e3 : (M.submatrix f g + s • vecMulVec (u ∘ f) (v ∘ g)).rank =
      (M.submatrix f g).rank + 1 := by omega
  have e4 := rk1_const (M.submatrix f g) (u ∘ f) (v ∘ g) s s' hs' e3
  have e5 := rk1_le M u v s'
  have e6 : (M + s' • vecMulVec u v).rank ≠ M.rank + 1 := by
    intro h
    have := rk1_const M u v s' s hs h
    omega
  have e7 : ((M + s' • vecMulVec u v).submatrix f g).rank ≤ (M + s' • vecMulVec u v).rank :=
    Matrix.rank_submatrix_le _ f g
  rw [sub_formula] at e7
  omega

end P2M_37ea7f3b

open CatalyticMatching CatalyticMatching.General CatalyticMatching.General.Supplement

/-- Lemma 4.3 (2B′) p.23. Reading: the printed ∃u fixes any chosen newly deficient tag u,
as in the proof; that same u is deficient after every replacement other than a i. -/
theorem solution {F : Type} [Field F] {r c : ℕ} (A : MixedMatrix r c F)
    (a : MixedVar A → F) (i : MixedVar A) (b : F) (k : ℕ)
    (hbase : (mixedEval A a).rank = k)
    (hequal : (mixedEval A (perturbVar a i b)).rank = k)
    (u : Tag r c)
    (hu : u ∈ rectDeficiency (mixedEval A (perturbVar a i b)) \ rectDeficiency (mixedEval A a)) :
    ∀ b' : F, b' ≠ a i → u ∈ rectDeficiency (mixedEval A (perturbVar a i b')) := by
  intro b' hb'
  have hval : ∀ (a' : MixedVar A → F) (x : Fin r) (y : Fin c) (h : A x y = none),
      mixedEval A a' x y = a' ⟨(x, y), h⟩ := by
    intro a' x y h
    unfold mixedEval mixedSubst
    split
    · rfl
    · simp_all
  have hfix : ∀ (a' : MixedVar A → F) (x : Fin r) (y : Fin c) (s : F), A x y = some s →
      mixedEval A a' x y = s := by
    intro a' x y s h
    unfold mixedEval mixedSubst
    split
    · simp_all
    · simp_all
  have hent : ∀ t : F, mixedEval A (perturbVar a i t) =
      mixedEval A a + (t - a i) • Matrix.vecMulVec (Pi.single i.1.1 1) (Pi.single i.1.2 1) := by
    intro t
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    rcases hA : A x y with _ | s
    · rw [hval _ x y hA, hval _ x y hA]
      unfold perturbVar
      set j : MixedVar A := ⟨(x, y), hA⟩ with hj
      by_cases hxy : j = i
      · rw [← hxy, Function.update_self]
        have hx : x = j.1.1 := rfl
        have hy : y = j.1.2 := rfl
        simp only [Pi.single_apply, ← hx, ← hy, if_true]
        ring
      · rw [Function.update_of_ne hxy]
        have hne : ¬ (x = i.1.1 ∧ y = i.1.2) := by
          rintro ⟨h1, h2⟩
          exact hxy (Subtype.ext (Prod.ext h1 h2))
        by_cases hx : x = i.1.1
        · have hy : ¬ y = i.1.2 := fun hy => hne ⟨hx, hy⟩
          simp [hx, hy]
        · simp [Pi.single_apply, hx]
    · rw [hfix _ x y s hA, hfix _ x y s hA]
      have hne : ¬ (x = i.1.1 ∧ y = i.1.2) := by
        rintro ⟨rfl, rfl⟩
        have := i.2
        rw [hA] at this
        exact absurd this (by simp)
      by_cases hx : x = i.1.1
      · have hy : ¬ y = i.1.2 := fun hy => hne ⟨hx, hy⟩
        simp [hx, hy]
      · simp [Pi.single_apply, hx]
  have hba : b ≠ a i := by
    rintro rfl
    have : perturbVar a i (a i) = a := Function.update_eq_self i a
    rw [this] at hu
    exact hu.2 hu.1
  obtain ⟨hu1, hu2⟩ := hu
  simp only [rectDeficiency, Set.mem_setOf_eq, Set.mem_diff] at hu1 hu2 ⊢
  rw [hbase] at hu2
  rw [hent] at hu1 hequal ⊢
  cases u with
  | inl i0 =>
    simp only [deletedRank] at hu1 hu2 ⊢
    rw [hequal] at hu1
    exact P2M_37ea7f3b.main _ _ _ _ _ (sub_ne_zero.mpr hba) (sub_ne_zero.mpr hb') _ _ k hbase
      hequal hu1 hu2
  | inr j0 =>
    simp only [deletedRank] at hu1 hu2 ⊢
    rw [hequal] at hu1
    exact P2M_37ea7f3b.main _ _ _ _ _ (sub_ne_zero.mpr hba) (sub_ne_zero.mpr hb') _ _ k hbase
      hequal hu1 hu2
