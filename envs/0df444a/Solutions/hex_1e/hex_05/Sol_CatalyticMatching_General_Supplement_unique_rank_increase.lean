-- Prove2me | solution 1 for CatalyticMatching.General.Supplement.unique_rank_increase
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:38:14.352307+00:00
-- url     : https://prove2.me/submissions/705bcefb-1e78-4524-99cd-5c3c6f38ae8d

import Definitions.hex_b3.hex_dc.Def_CatalyticMatching_General_Supplement_MixedMatrix

namespace P2M_1e0587cb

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

end P2M_1e0587cb

open CatalyticMatching CatalyticMatching.General CatalyticMatching.General.Supplement

/-- Lemma 4.2 (2A′) p.23. Every replacement other than the current value a i raises the
rank by exactly one. Stated over any field and for any witnessing value b. -/
theorem solution {F : Type} [Field F] {r c : ℕ} (A : MixedMatrix r c F)
    (a : MixedVar A → F) (i : MixedVar A) (b : F)
    (hb : (mixedEval A (perturbVar a i b)).rank = (mixedEval A a).rank + 1) :
    ∀ b' : F, b' ≠ a i →
      (mixedEval A (perturbVar a i b')).rank = (mixedEval A a).rank + 1 := by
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
    rw [this] at hb
    omega
  rw [hent] at hb ⊢
  exact P2M_1e0587cb.rk1_const _ _ _ (b - a i) (b' - a i) (sub_ne_zero.mpr hb') hb
